import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s24300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008916274136809539) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 7527136368864564609070) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916693) (lf 8560117989505461846028) (lf 14295916693) (lf 14295916693)) (lf 8523800663)) (node (node (lf 109960357789828) (lf 98964502642704) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 8855337980866691924032) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 1098959680723877908) (lf 1810643) (lf 1810643)) (lf 3227913)) (node (node (lf 99516339626131) (lf 9298059818845317169180) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417373) (lf 6051162634893771505672) (lf 1417373) (lf 1417373)) (node (lf 15906709733) (lf 972867685371478052) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 15101075615) (lf 7084369471799921393704) (lf 15101075615) (lf 15101075615)) (node (lf 128107668906121) (lf 9076626821371245559816) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 1044943972181082182) (lf 132507057823949) (lf 132507057823949)) (lf 8456265744))) (node (node (node (lf 1089541) (lf 123153758814275) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 819754096684089396) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215151126) (lf 9076842996352382992396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 974905)) (node (node (lf 42334217805837) (lf 1135019264605519888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9298167925027583557696) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 8707908119275567382548) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 118208171532435) (lf 9298239962830412316700) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581241) (lf 8707502788712033533960) (lf 1581241) (lf 1581241)) (node (lf 7449927751) (lf 1044925280483409956) (lf 7449927751) (lf 7449927751)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 9298113868637915480104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980237) (lf 8707908112678497615880) (lf 13758980237) (lf 13758980237)) (node (lf 16175194343) (lf 1062977062656868432) (lf 16175194343) (lf 16175194343)) (lf 864777994370547742))) (node (node (node (lf 1351813) (lf 819741997224149008) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 9298077846437966217268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191327264458147414166) (lf 8560027918612425900046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1040507)) (node (node (lf 81604190059559036492267526) (lf 7822176177757792567324) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135252212498582) (lf 9298113888429124780108) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101321375) (lf 9076545764274534137878) (lf 15101321375) (lf 15101321375)) (lf 3309861)) (node (node (lf 5973155863) (lf 864777998329970718) (lf 5973155863) (lf 5973155863)) (node (lf 12027736550504451858498) (lf 7969669054559328321544) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584161865) (lf 8560181054193896308774) (lf 7584161865) (lf 7584161865)) (lf 3342703)) (node (node (lf 127005875314855) (lf 7527082324569524437036) (lf 127005875314855) (lf 127005875314855)) (node (lf 130856783528078) (lf 666609716033650700) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584194641) (lf 9076870070726705397868) (lf 7584194641) (lf 7584194641)) (lf 918828892922937388))) (node (node (node (lf 10134610055) (lf 783720896249823248) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688721) (lf 7896125297933001785398) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441764553) (lf 9076842997451894620174) (lf 119311441764553) (lf 119311441764553)) (lf 8523620417)) (node (node (lf 44531361882121) (lf 7822230220953321111580) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565532897460) (lf 1008923972731666518) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 9003056025554968707094) (lf 1925349) (lf 1925349)) (lf 3506485)) (node (node (lf 1279072873654468620) (lf 6641602578033813061672) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259986953) (lf 8560036922513145774088) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 134148203872304) (lf 7449976939) (lf 7449976939)) (lf 85766403489808)) (node (node (lf 57728185999399) (lf 7896125292435443646508) (lf 57728185999399) (lf 57728185999399)) (node (lf 5704933395) (lf 7969732107153134878732) (lf 5704933395) (lf 5704933395)) (lf 16577880275) (lf 918839888039215168)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158642372675) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 8855301942174068244526) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564368533) (lf 891789697402585100) (lf 14564368533) (lf 14564368533)) (lf 135805189939383)) (node (node (lf 109962438189188) (lf 918839882200645648) (lf 109962438189188) (lf 109962438189188)) (node (lf 11363446580124630417428) (lf 7896125303430559924288) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728715) (lf 8560117993903508357140) (lf 1728715) (lf 1728715)) (lf 3195149)) (node (node (lf 954862087519248530) (lf 8265060165114212745244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592303) (lf 630578719991365640) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 1098968476816900132) (lf 16443613413) (lf 16443613413)) (lf 3178833)) (node (node (lf 123158188507292) (lf 8265006128515753967656) (lf 123158188507292) (lf 123158188507292)) (node (lf 15772262603) (lf 8707754990291166740488) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 8560262136579375169606) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 864780749122306076))) (node (node (node (lf 1409392645) (lf 138546921832515) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 7896071253637961613364) (lf 11611185293) (lf 11611185293)) (node (lf 135804250415315) (lf 6789068429939049660430) (lf 135804250415315) (lf 135804250415315)) (lf 958569)) (node (node (lf 112711552835723) (lf 1080981565829988368) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239992635415) (lf 1135012667670364224) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 9076861015148939018260) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 118209782210711) (lf 8855193846986918133790) (lf 118209782210711) (lf 118209782210711)) (node (lf 14295867593) (lf 666607514862911496) (lf 14295867593) (lf 14295867593)) (node (lf 6912794663) (lf 1107975676206120996) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 963862687690440744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906480269) (lf 9003074032256896827400) (lf 15906480269) (lf 15906480269)) (node (lf 16040911023) (lf 1099008059235991632) (lf 16040911023) (lf 16040911023)) (lf 963857187447791646))) (node (node (node (lf 2617319431) (lf 86869874556944) (lf 2617319431) (lf 2617319431)) (node (lf 15973343374) (lf 954862085505450036) (lf 15973343374) (lf 15973343374)) (node (lf 1777753) (lf 9076536752677232869390) (lf 1777753) (lf 1777753)) (lf 14020088513050675347548)) (node (node (lf 11745222795) (lf 7527046286976412385308) (lf 11745222795) (lf 11745222795)) (node (lf 466999) (lf 9298167931624653324364) (lf 466999) (lf 466999)) (node (lf 1843297) (lf 7305739397988488773654) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 5973155849) (lf 918821193858514974) (lf 5973155849) (lf 5973155849)) (node (lf 12027736550504384708614) (lf 6125057697579801018376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 8707908129171172032550) (lf 132506789404873) (lf 132506789404873)) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 810742499382820908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388905489) (lf 8781316788803793485836) (lf 44535388905489) (lf 44535388905489)) (lf 7584161841) (lf 94568939765804))) (node (node (node (lf 13355901063) (lf 1080958476085461008) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446957) (lf 954863185017077814) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866687700) (lf 675621313334919188) (lf 123159866687700) (lf 123159866687700)) (lf 8389533793)) (node (node (lf 10035389073414974177288) (lf 7084369465202851627036) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516147) (lf 9298240000213807661152) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 9076897045045469675542) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 14832345229) (lf 8855211866882985787432) (lf 14832345229) (lf 14832345229)) (node (lf 57730333745161) (lf 74772159791112) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1108016358136594480) (lf 1941613) (lf 1941613)) (lf 95668450738192)) (node (node (lf 57727649128485) (lf 9298113870836938735660) (lf 57727649128485) (lf 57727649128485)) (node (lf 16309215443) (lf 747674507178983436) (lf 16309215443) (lf 16309215443)) (lf 8389566517) (lf 963875884313002048)))) (node (node (node (node (lf 1335429) (lf 116556688949315) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 9298122879135705120814) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 9076689873965052117004) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)) (node (node (lf 9597722763) (lf 1080969471201902608) (lf 9597722763) (lf 9597722763)) (node (lf 12416622757) (lf 7896161332227578953792) (lf 12416622757) (lf 12416622757)) (node (lf 8389402717) (lf 8560181044298291658772) (lf 8389402717) (lf 8389402717)) (lf 3211535)) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 9002641686692668473352) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 7969822192339821985828) (lf 16443547813) (lf 16443547813)) (lf 3424597)) (node (node (lf 319523) (lf 7822320299542938452008) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 1044909887320621064) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 9003056051943247773766) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918820090991370268))) (node (node (node (lf 10000343173) (lf 864776894657298448) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 7527172400960118521908) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 6789077437138304417806) (lf 122610110881943) (lf 122610110881943)) (lf 7852597305)) (node (node (lf 774704907278172292) (lf 123153758814224) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 954873080621727816) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 6789140491931134230550) (lf 6510338135) (lf 6510338135)) (lf 3440927)) (node (node (lf 963870386419851410) (lf 810734802801426462) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14295867525) (lf 7969660047360073564168) (lf 14295867525) (lf 14295867525)) (node (lf 15638257831) (lf 9076843009546522525732) (lf 15638257831) (lf 15638257831)) (lf 3178857)) (node (node (lf 8412526040113556504708) (lf 1134999473530830888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040681615) (lf 6789041407241773760524) (lf 16040681615) (lf 16040681615)) (node (lf 7584211049) (lf 9003056061838852423768) (lf 7584211049) (lf 7584211049)) (lf 774711505823563816))) (node (node (node (lf 4764852231) (lf 864783491727163408) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 9298239976024551850036) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401673) (lf 828740402130911246) (lf 5973401673) (lf 5973401673)) (lf 115457101795695841518534718)) (node (node (lf 783713206178758790) (lf 774704906270769180) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466997) (lf 8265105231896812109908) (lf 466997) (lf 466997)) (node (lf 15101305049) (lf 891795194960723990) (lf 15101305049) (lf 15101305049)) (lf 3457325)) (node (node (lf 1261056277933621256) (lf 8855401012569777553438) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 14430036103) (lf 738665111048454152) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 1044936275599491120) (lf 132506789388457) (lf 132506789388457)) (lf 3416479)) (node (node (lf 26940786663461) (lf 7896071249239915102252) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843385361) (lf 675616915288408076) (lf 62127843385361) (lf 62127843385361)) (lf 132507124990184) (lf 864790088998453300))) (node (node (node (lf 4899020807) (lf 1008901980485435408) (lf 4899020807) (lf 4899020807)) (node (lf 62126769446929) (lf 9298167919530025418806) (lf 62126769446929) (lf 62126769446929)) (node (lf 778333) (lf 738671705970737172) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 14161191059) (lf 7527136358968959959068) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532353863706) (lf 74772159619080) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1990819) (lf 747687703466000420) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 8264925063722461151272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15638012103) (lf 1098953083654111240) (lf 15638012103) (lf 15638012103)) (node (lf 62129722466349) (lf 9076689898154307928120) (lf 62129722466349) (lf 62129722466349)) (lf 105557613084688)) (node (node (lf 31339370061833) (lf 1008900882987483180) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 972854491231944716) (lf 1744981) (lf 1744981)) (lf 139104664576213) (lf 1080969474624847936)))) (node (node (node (node (lf 1204363) (lf 1135030259721961507) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1080959576537169966) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 1098955282677628940) (lf 52232641372183) (lf 52232641372183)) (lf 7986913369)) (node (node (lf 42333143932939) (lf 1080973869248479248) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 8855401031261475225664) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 1044916484390387732) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 5838921751) (lf 9298122869240100470812) (lf 5838921751) (lf 5838921751)) (node (lf 8523341855) (lf 639585917098639368) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 8560181053094384680996) (lf 7986815079) (lf 7986815079)) (lf 3408215)) (node (node (lf 29140078370853) (lf 9298059825442386935848) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124497688531386380) (lf 1107960283043332104) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503521126143666995246) (lf 9076897071433748742214) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1134992876326379548))) (node (node (node (lf 11074117765) (lf 85770362912784) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 9298059832039456702516) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 6789140487533087719438) (lf 118211661586583) (lf 118211661586583)) (lf 729145)) (node (node (lf 7527046286980775231620) (lf 6346436651858344083484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101167352037526) (lf 9298167929425630068808) (lf 101167352037526) (lf 101167352037526)) (node (lf 6376054815) (lf 8560027923010472411158) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 3825393685) (lf 7379562407478526738462) (lf 3825393685) (lf 3825393685)) (node (lf 125358554284164) (lf 675614714117668872) (lf 125358554284164) (lf 125358554284164)) (node (lf 16577781959) (lf 91264834207782) (lf 16577781959) (lf 16577781959)) (lf 3342697)) (node (node (lf 88859811120682653817520134) (lf 8855220876281263800364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040845455) (lf 6124985642184786214924) (lf 16040845455) (lf 16040845455)) (node (lf 7584210993) (lf 8781713156148537688168) (lf 7584210993) (lf 7584210993)) (lf 783720904101576748))) (node (node (node (lf 9597689991) (lf 1008898681950502928) (lf 9597689991) (lf 9597689991)) (node (lf 26941189333009) (lf 9298023804341949300790) (lf 26941189333009) (lf 26941189333009)) (node (lf 729173) (lf 9076689875064563744782) (lf 729173) (lf 729173)) (lf 1040497)) (node (node (lf 26939175854089) (lf 9297942725255005323292) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107974313) (lf 9298239993616737894484) (lf 101717107974313) (lf 101717107974313)) (node (lf 876647) (lf 1062931982679932950) (lf 876647) (lf 876647)) (lf 3244337)) (node (node (lf 1286173) (lf 9298239963929923944478) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 747672308155727880) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 1107994367903711280) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359103)) (node (node (lf 31339370061863) (lf 864785694911365164) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716473473078722576) (lf 738667307924226060) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16175169768) (lf 864791194952532022))) (node (node (node (lf 79791760605864921497911300) (lf 900818886352863248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91882494649641645356941328) (lf 7527172407557188288576) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1007711) (lf 8707601874500905631764) (lf 1007711) (lf 1007711)) (lf 3514795)) (node (node (lf 3557007381) (lf 8855301932278463594524) (lf 3557007381) (lf 3557007381)) (node (lf 2072769) (lf 1108015258960576620) (lf 2072769) (lf 2072769)) (node (lf 7852597349) (lf 9076545771971115532324) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 14966579351) (lf 7822230227550390878248) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147913) (lf 7969822176946659196936) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 1098979471933440056) (lf 139104396091627) (lf 139104396091627)) (lf 131952334995472)) (node (node (lf 101716168335525) (lf 9297969756748374245422) (lf 101716168335525) (lf 101716168335525)) (node (lf 12544308436063486623764) (lf 1107962482066325516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1135041812513849524) (lf 105564056043584))))) (node (node (node (node (node (lf 90117) (lf 109959619084355) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 7822284274044454305838) (lf 101716168319113) (lf 101716168319113)) (node (lf 134705007239381) (lf 8781478918390379118604) (lf 134705007239381) (lf 134705007239381)) (lf 8523800631)) (node (node (lf 900812293645844612) (lf 900819985864507408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638464533) (lf 9298059838636526469184) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 7305739396888977145876) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 99516339626117) (lf 900805695837372444) (lf 99516339626117) (lf 99516339626117)) (node (lf 2072749) (lf 630578717843881992) (lf 2072749) (lf 2072749)) (node (lf 16443580645) (lf 1044925280483147812) (lf 16443580645) (lf 16443580645)) (lf 3375437)) (node (node (lf 15101075613) (lf 7896026211044618059816) (lf 15101075613) (lf 15101075613)) (node (lf 1044953874296258696) (lf 891787498379329544) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 1062958370958999622) (lf 132507057823917) (lf 132507057823917)) (lf 711654507528044572))) (node (node (node (lf 872488965) (lf 131952335110256) (lf 872488965) (lf 872488965)) (node (lf 11068262641749675245580) (lf 7379562419573154644020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511405016791359471638) (lf 9076861010750892507148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986815065)) (node (node (lf 81000833945388945089052676) (lf 112158642372624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 1008911878103760960) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305037) (lf 9003056024455457079316) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 118209782145171) (lf 1080949680932519964) (lf 118209782145171) (lf 118209782145171)) (node (lf 581699) (lf 5534689829625983565832) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1062939679261327396) (lf 7449927719) (lf 7449927719)) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 8265105207707556298792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130305886871693) (lf 9003056017858387312648) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 1099005860212703312) (lf 132507192058031) (lf 132507192058031)) (lf 900806791725080606))) (node (node (node (lf 1105927) (lf 900806791724777488) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 918833288486420532) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 8707601871202370748430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 9961448974183116652550) (lf 8855193845887406506012) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515577) (lf 954875279644983372) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 82468741185558) (lf 1827031) (lf 1827031)) (lf 3162407)) (node (node (lf 3825377289) (lf 9298059819944828796958) (lf 3825377289) (lf 3825377289)) (node (lf 12027664485213765386246) (lf 8559964864919107715080) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584161833) (lf 9076689888258703278118) (lf 7584161833) (lf 7584161833)) (lf 3482023)) (node (node (lf 127005875364007) (lf 7896017206044386557996) (lf 127005875364007) (lf 127005875364007)) (node (lf 130856783495310) (lf 7969660049559096819724) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584194609) (lf 9076897092324469669996) (lf 7584194609) (lf 7584194609)) (lf 1008900885470511148))) (node (node (node (lf 11208351879) (lf 810742494416699408) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605737) (lf 9298077847537477845046) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509769) (lf 9076861011850404134926) (lf 123709622509769) (lf 123709622509769)) (lf 1024113)) (node (node (lf 44533509398541) (lf 8264952078723155656732) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717040857256) (lf 9298239994716249522262) (lf 101717040857256) (lf 101717040857256)) (node (lf 1990885) (lf 9076843001849941131286) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 10537312397) (lf 7084324435803647606824) (lf 10537312397) (lf 10537312397)) (node (lf 57730333810761) (lf 8707610875103090622472) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1108013059601662000) (lf 16040960235) (lf 16040960235)) (lf 86865915133968)) (node (node (lf 57727112241161) (lf 8265060173910305767468) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 8560027917512914272268) (lf 14430150867) (lf 14430150867)) (lf 135256306770130) (lf 918839882200670272)))) (node (node (node (node (lf 1106053) (lf 963886874261880899) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 9298023799943902789678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134704738771093) (lf 8560181039900245147660) (lf 134704738771093) (lf 134704738771093)) (lf 135805928259798)) (node (node (lf 1138699) (lf 954868679756480528) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741530148) (lf 8855355995265201438784) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122060556353738) (lf 8707691946493453205524) (lf 122060556353738) (lf 122060556353738)) (lf 3244301)) (node (node (lf 954862087049461892) (lf 8855355975473992138780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 7969624018563054534664) (lf 4362592287) (lf 4362592287)) (node (lf 1941733) (lf 1107975676205858852) (lf 1941733) (lf 1941733)) (lf 3244369)) (node (node (lf 15033958558) (lf 8855301938875533361192) (lf 15033958558) (lf 15033958558)) (node (lf 13758980235) (lf 9002902895471056437256) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 8707836089169320017990) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 864776894858919964))) (node (node (node (lf 2483134469) (lf 711654505045000208) (lf 2483134469) (lf 2483134469)) (node (lf 15906218149) (lf 8855301945472603127860) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748119) (lf 666610815545278478) (lf 119311441748119) (lf 119311441748119)) (lf 958553)) (node (node (lf 112710479093893) (lf 1135024762163740688) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 918844283602698312) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353237) (lf 9076897043945958047764) (lf 16980353237) (lf 16980353237)) (lf 3522845)) (node (node (lf 118209782145159) (lf 7084360459103108497438) (lf 118209782145159) (lf 118209782145159)) (node (lf 15369609417) (lf 6789068426640514777096) (lf 15369609417) (lf 15369609417)) (node (lf 16040927463) (lf 8560262117887677497380) (lf 16040927463) (lf 16040927463)) (lf 3408225)) (node (node (lf 8412526040113757855906) (lf 9298167911833444024360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1062970472097464460) (lf 9076861008551869251592) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080995317913796782) (lf 1108015258624950352) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1008893184392585246))) (node (node (node (lf 4764803079) (lf 774711497837576208) (lf 4764803079) (lf 4764803079)) (node (lf 130853629116558) (lf 9298122882434240004148) (lf 130853629116558) (lf 130853629116558)) (node (lf 5973401685) (lf 828740400520232974) (lf 5973401685) (lf 5973401685)) (lf 16980549869)) (node (node (lf 10671480967) (lf 7895981168451274506268) (lf 10671480967) (lf 10671480967)) (node (lf 4362543157) (lf 9298239989218691383372) (lf 4362543157) (lf 4362543157)) (node (lf 6510288977) (lf 828744800177422358) (lf 6510288977) (lf 6510288977)) (lf 3326247)) (node (node (lf 1261056275651919880) (lf 8855392005370522796062) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14430052551) (lf 738665108900970504) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404841) (lf 9076861025044543668262) (lf 132506789404841) (lf 132506789404841)) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 7379562415175108132908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395921) (lf 9002677717688710758412) (lf 53331750395921) (lf 53331750395921)) (lf 62129454063665) (lf 864786796906020910))) (node (node (node (lf 13356032135) (lf 1135001672419213328) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 8855401025763917086774) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311374647496) (lf 7969669061156398088212) (lf 119311374647496) (lf 119311374647496)) (lf 925793)) (node (node (lf 10035389090457605750796) (lf 9297978754052024352796) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 516139) (lf 1080987064327864416) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 747687701318516772) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 121506572181645) (lf 774711503340535848) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101460473106039095304) (lf 972852292208689160) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 59930564993069) (lf 891813886658396216) (lf 59930564993069) (lf 59930564993069)) (lf 98966985670672)) (node (node (lf 31338833158153) (lf 9298122878036193493036) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430134419) (lf 828739301008605196) (lf 14430134419) (lf 14430134419)) (lf 7852433461) (lf 963875879145463872)))) (node (node (node (node (lf 1138823) (lf 1008923970718318659) (lf 1138823) (lf 1138823)) (node (lf 1044936279962452104) (lf 963865986225324078) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 65426915254343) (lf 972854491232206860) (lf 65426915254343) (lf 65426915254343)) (lf 135805122822326)) (node (node (lf 13624254603) (lf 1135012667535654928) (lf 13624254603) (lf 13624254603)) (node (lf 12416622741) (lf 8855392024062220468288) (lf 12416622741) (lf 12416622741)) (node (lf 6510321693) (lf 8707754996888236507156) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 2080563219) (lf 8855392004271011168284) (lf 2080563219) (lf 2080563219)) (node (lf 8523341879) (lf 9076428662987640897544) (lf 8523341879) (lf 8523341879)) (node (lf 1876133) (lf 8560118002699601379364) (lf 1876133) (lf 1876133)) (lf 3473749)) (node (node (lf 1351843) (lf 7896107275837910876200) (lf 1351843) (lf 1351843)) (node (lf 59928820162635) (lf 1062924286098538504) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298240007367613317292) (lf 9076843028238220197958) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 954848888547205148))) (node (node (node (lf 11074084997) (lf 954848888546885648) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 7822320306140008218676) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415303) (lf 9076473702282449567758) (lf 135804250415303) (lf 135804250415303)) (lf 7852466233)) (node (node (lf 918820095354028164) (lf 1135039055815114768) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 8265105225299742343240) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 7305649325995941199894) (lf 8523620447) (lf 8523620447)) (lf 3473695)) (node (node (lf 963870385950048390) (lf 8855256897381701435422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554317000) (lf 8559955857719852957704) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577847527) (lf 9076861023945032040484) (lf 16577847527) (lf 16577847527)) (lf 3211625)) (node (node (lf 1368103) (lf 7084333445201925619756) (lf 1368103) (lf 1368103)) (node (lf 16040845511) (lf 639588118269378572) (lf 16040845511) (lf 16040845511)) (node (lf 62129856913489) (lf 9076843038133824847960) (lf 62129856913489) (lf 62129856913489)) (lf 810740302842593320))) (node (node (node (lf 2617434119) (lf 918826688060915728) (lf 2617434119) (lf 2617434119)) (node (lf 26941189365777) (lf 1080962875072053300) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973401673) (lf 7969822180245194080270) (lf 5973401673) (lf 5973401673)) (lf 1040509)) (node (node (lf 9346855575561) (lf 7084333436405832597532) (lf 9346855575561) (lf 9346855575561)) (node (lf 532537) (lf 9298122900026426048596) (lf 532537) (lf 532537)) (node (lf 123709958095064) (lf 8707754997987748134934) (lf 123709958095064) (lf 123709958095064)) (lf 3506477)) (node (node (lf 237595) (lf 9298122870339612098590) (lf 237595) (lf 237595)) (node (lf 1035945575462789254) (lf 8560027915313891016712) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789159081) (lf 1062950674377408560) (lf 132506789159081) (lf 132506789159081)) (lf 3441021)) (node (node (lf 31338833174565) (lf 8265006130714777223212) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716473473078755400) (lf 7969669056758351577100) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507124990184) (lf 1008905283517022260))) (node (node (node (lf 2751602697) (lf 1135002771930857488) (lf 2751602697) (lf 2751602697)) (node (lf 91882494649641645491191848) (lf 1008906380545622070) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 761939) (lf 7305649324896429572116) (lf 761939) (lf 761939)) (lf 3293443)) (node (node (lf 115458788458643) (lf 7822284264148849655836) (lf 115458788458643) (lf 115458788458643)) (node (lf 1581237) (lf 74775045734408) (lf 1581237) (lf 1581237)) (node (lf 1089999768121016482) (lf 7969741127546529169444) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 8855220874082240544808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512009) (lf 1107960283043069960) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 972878680488017976) (lf 68726792233005) (lf 68726792233005)) (lf 116553870237712)) (node (node (lf 57728186064937) (lf 9298239971626505338924) (lf 57728186064937) (lf 57728186064937)) (node (lf 12544308438262711230546) (lf 1044912086343614476) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139104664461525) (lf 1080969471201927232)))) (node (node (node (node (lf 1335435) (lf 1135030262339436640) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1135002772065714222) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 1107962482066587660) (lf 65426780905495) (lf 65426780905495)) (lf 7986913337)) (node (node (lf 24740957921293) (lf 1135017065582231568) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148056213) (lf 9298122889031309770816) (lf 12148056213) (lf 12148056213)) (node (lf 8389369933) (lf 1062930883168305172) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 47832447049751) (lf 963856090620674076) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 6789041405042750504968) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 8707755005684329529380) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 29140078338053) (lf 9298077839840896450600) (lf 29140078338053) (lf 29140078338053)) (node (lf 12249124504285601153036) (lf 8560262102494514708488) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503584177088541540398) (lf 1044953867785797712) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 89620667678748))) (node (node (node (lf 1155205) (lf 756691601501437968) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 900818889976905780) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976533143) (lf 7305649321597894688782) (lf 122609976533143) (lf 122609976533143)) (lf 7047159865)) (node (node (lf 918828892453707908) (lf 6641584557038233780252) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135252279746726) (lf 1008916276150272072) (lf 135252279746726) (lf 135252279746726)) (node (lf 8523603999) (lf 8781388851895389683734) (lf 8523603999) (lf 8523603999)) (lf 3195173)) (node (node (lf 5972877333) (lf 7822284265248361283614) (lf 5972877333) (lf 5972877333)) (node (lf 125358554316932) (lf 6789077433839769534472) (lf 125358554316932) (lf 125358554316932)) (node (lf 16577781927) (lf 1044926379994775590) (lf 16577781927) (lf 16577781927)) (lf 3342701)) (node (node (lf 88859811120685952352403462) (lf 783720901618548780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130856783528134) (lf 666609713886167052) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 9003074085033454960744) (lf 62129856716849) (lf 62129856716849)) (lf 810742501865848876))) (node (node (node (lf 10134560903) (lf 1080956277062172688) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688745) (lf 864791192469504054) (lf 62125695688745) (lf 62125695688745)) (node (lf 794713) (lf 972855590743834638) (lf 794713) (lf 794713)) (lf 1040481)) (node (node (lf 44531361898505) (lf 7084360458003596869660) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288719529) (lf 1080980467258097748) (lf 106115288719529) (lf 106115288719529)) (node (lf 876579) (lf 1107967979624726550) (lf 876579) (lf 876579)) (lf 3309873)) (node (node (lf 1279038238836817932) (lf 1080950780444147742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 6789149491433807593480) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110232232) (lf 118753162035248) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3383707)) (node (node (lf 26940786663433) (lf 9298059827641410191404) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461164236816) (lf 6789140486433576091660) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1990771) (lf 1008906378532118582))) (node (node (node (lf 110512261111943) (lf 918833285130780688) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691421747) (lf 7822320312737077985344) (lf 3691421747) (lf 3691421747)) (node (lf 680011) (lf 828743699055116308) (lf 680011) (lf 680011)) (lf 3383707)) (node (node (lf 5704491029) (lf 9298023790048298139676) (lf 5704491029) (lf 5704491029)) (node (lf 1482925) (lf 5239505895649074839560) (lf 1482925) (lf 1482925)) (node (lf 7047258149) (lf 828752495148138532) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 122056462221454) (lf 8264952085320225423400) (lf 122056462221454) (lf 122056462221454)) (node (lf 15638143177) (lf 8560117987306438590472) (lf 15638143177) (lf 15638143177)) (node (lf 132507057873101) (lf 1107986671322398776) (lf 132507057873101) (lf 132507057873101)) (lf 138549404860432)) (node (node (lf 128104447402149) (lf 810743598894448686) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308438262711230484) (lf 7305739392490930634764) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1103514964915290292) (lf 105561572532288))))) (node (node (node (node (node (lf 286725) (lf 954875276826345539) (lf 286725) (lf 286725)) (node (lf 128105521160357) (lf 7896071250339426730030) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510599237781) (lf 9002839847275296391180) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575)) (node (node (lf 900812293645844612) (lf 100064014286864) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864357) (lf 900825487046672448) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 828743700665794580) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 7822338307344378200092) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2072733) (lf 6789032397843495747592) (lf 2072733) (lf 2072733)) (node (lf 1908965) (lf 1062939679261065252) (lf 1908965) (lf 1908965)) (lf 3457357)) (node (node (lf 12886196380) (lf 819747499614322728) (lf 12886196380) (lf 12886196380)) (node (lf 1663051) (lf 7969885227341442498568) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 1098987168514834502) (lf 139104396091597) (lf 139104396091597)) (lf 756694358065217564))) (node (node (node (lf 1409359877) (lf 131949851967555) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 7527136372163099492404) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215052822) (lf 6051198666989325418510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986815033)) (node (node (lf 81000834017446539126980612) (lf 1135023662652096528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 9298239982621621616704) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980386013) (lf 9076843000750429503508) (lf 16980386013) (lf 16980386013)) (lf 3440925)) (node (node (lf 100615985488007) (lf 1134992876461064220) (lf 100615985488007) (lf 100615985488007)) (node (lf 614467) (lf 6051198663690790535176) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1071946878650286116) (lf 7986798663) (lf 7986798663)) (lf 3440987)) (node (node (lf 95119098552453) (lf 8855401018067335692328) (lf 95119098552453) (lf 95119098552453)) (node (lf 15906611405) (lf 9076842994153359736840) (lf 15906611405) (lf 15906611405)) (node (lf 16175194287) (lf 1108013059601662032) (lf 16175194287) (lf 16175194287)) (lf 918821190502998046))) (node (node (node (lf 1006706695) (lf 963857187447488528) (lf 1006706695) (lf 1006706695)) (node (lf 11745411214) (lf 8265096207105371308084) (lf 11745411214) (lf 11745411214)) (node (lf 9076798002144061472918) (lf 8781388847497343172622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389566573)) (node (node (lf 9961448981879765196806) (lf 9297915703657241051164) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3825655861) (lf 9298122895628379537484) (lf 3825655861) (lf 3825655861)) (node (lf 14967038111) (lf 972859988790083606) (lf 14967038111) (lf 14967038111)) (lf 3211559)) (node (node (lf 5972860937) (lf 900806795349000222) (lf 5972860937) (lf 5972860937)) (node (lf 12027736542807803314182) (lf 9002686722688942260232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047028777) (lf 1044926379995037734) (lf 7047028777) (lf 7047028777)) (lf 3277173)) (node (node (lf 6715398561535624495238) (lf 8264952087519248678956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770662473870) (lf 8559955859918876213260) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 62129722499121) (lf 1080958479508570156))) (node (node (node (lf 13355835527) (lf 819749693805658128) (lf 13355835527) (lf 13355835527)) (node (lf 26941055115281) (lf 918834387998048310) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709622493385) (lf 675621311187435540) (lf 123709622493385) (lf 123709622493385)) (lf 1024097)) (node (node (lf 44533509398537) (lf 9297969746852769595420) (lf 44533509398537) (lf 44533509398537)) (node (lf 105565532897448) (lf 1080981566769725526) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 9076861016248450646038) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 1286293) (lf 7527046293573482151976) (lf 1286293) (lf 1286293)) (node (lf 48933703852041) (lf 828737101985349640) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1099008059235991600) (lf 16040943819) (lf 16040943819)) (lf 92369915805712)) (node (node (lf 31339370061861) (lf 918828890439909420) (lf 31339370061861) (lf 31339370061861)) (node (lf 16309199059) (lf 9002749775282748817420) (lf 16309199059) (lf 16309199059)) (lf 2007157) (lf 954868685058244672)))) (node (node (node (node (lf 1138821) (lf 1008922871206674499) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 864786794422992942) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832803989) (lf 8707754992490189996044) (lf 14832803989) (lf 14832803989)) (lf 135805928259766)) (node (node (lf 1006739467) (lf 963875879145439248) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530132) (lf 9298077853035035983936) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 9002839851673342902292) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 9298077833243826683932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523358271) (lf 8559919828922833928200) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 7305739405685070168100) (lf 15906676901) (lf 15906676901)) (lf 3375445)) (node (node (lf 15033958556) (lf 9298023796645367906344) (lf 15033958556) (lf 15033958556)) (node (lf 1925323) (lf 9076689871766028861448) (lf 1925323) (lf 1925323)) (node (lf 8855504637150434525356) (lf 9076770970644182138950) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 900805692213452828))) (node (node (node (lf 2483200005) (lf 756690501989793808) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 9298023803242437673012) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881991) (lf 7969660050658608447502) (lf 122610110881991) (lf 122610110881991)) (lf 958521)) (node (node (lf 112711552835717) (lf 117656200593424) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 8265096218100487585864) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353229) (lf 6125057705276382412822) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 819742003734659206) (lf 8264952079822667284510) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13758963845) (lf 7305577260705321746440) (lf 13758963845) (lf 13758963845)) (node (lf 16577798375) (lf 8781623046772594769956) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 1008898683964227624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040681671) (lf 6051171644292049518604) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 1108019656671526992) (lf 1974385) (lf 1974385)) (lf 1134993975838007326))) (node (node (node (lf 1543626759) (lf 783718697226534928) (lf 1543626759) (lf 1543626759)) (node (lf 130853629116558) (lf 9298167918430513791028) (lf 130853629116558) (lf 130853629116558)) (node (lf 5973401685) (lf 78070694674446) (lf 5973401685) (lf 5973401685)) (lf 139104597410012)) (node (node (lf 11745222791) (lf 8855211860285916020764) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 1080976069211586636) (lf 4362543157) (lf 4362543157)) (node (lf 12986944728738600517712) (lf 7969822184643240591382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375405)) (node (node (lf 1261056277933637652) (lf 9298113863140357341214) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 13490512007) (lf 6789140484234552836104) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 101160438923312) (lf 128108608430249) (lf 128108608430249)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 7527136367765052981292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418129) (lf 675616913140924428) (lf 62127843418129) (lf 62127843418129)) (lf 7583965233) (lf 95665967882286))) (node (node (node (lf 1122313) (lf 94566456066064) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 9298122883533751631926) (lf 35737416572945) (lf 35737416572945)) (node (lf 123159866687688) (lf 9076473705580984451092) (lf 123159866687688) (lf 123159866687688)) (lf 925761)) (node (node (lf 10035389090457605734408) (lf 819740902544556060) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1007679) (lf 1135030259856408672) (lf 1007679) (lf 1007679)) (node (lf 1990891) (lf 6789149506826970382372) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 1302559) (lf 7084333443002902364200) (lf 1302559) (lf 1302559)) (node (lf 12101532535098593320968) (lf 1044909887320358920) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930637) (lf 8560181064089500958776) (lf 68727060930637) (lf 68727060930637)) (lf 98960543219728)) (node (node (lf 57728185999397) (lf 963864886713696300) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309182611) (lf 891789696731316236) (lf 16309182611) (lf 16309182611)) (lf 68727329169461) (lf 1008911880586788928)))) (node (node (node (node (lf 1204359) (lf 1135024762163740739) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 9298167915131978907694) (lf 3154485291) (lf 3154485291)) (node (lf 48934106488855) (lf 1044912086343876620) (lf 48934106488855) (lf 48934106488855)) (lf 974965)) (node (node (lf 111060205011083) (lf 105561572507664) (lf 111060205011083) (lf 111060205011083)) (node (lf 101716973625493) (lf 9298113881832055013440) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820749) (lf 9076689878363098628116) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 3691241495) (lf 9298113862040845713436) (lf 3691241495) (lf 3691241495)) (node (lf 4228243487) (lf 5460875831733246869512) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 891802891542118436) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 1368227) (lf 8265042157312772997160) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1071931485487497224) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9076861042636729712710) (lf 1957999) (lf 1957999)) (lf 963856087936163868))) (node (node (node (lf 1122437) (lf 1008892084880637968) (lf 1122437) (lf 1122437)) (node (lf 61026184060967) (lf 8265042163909842763828) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441649815) (lf 6125057700878335901710) (lf 119311441649815) (lf 119311441649815)) (lf 860249)) (node (node (lf 918828891447050372) (lf 131949851967504) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 9298122893429356281928) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 738672807629848598) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 963870386419851398) (lf 9297978755151535980574) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 116561924391044) (lf 8707529810309797806088) (lf 116561924391044) (lf 116561924391044)) (node (lf 16040911047) (lf 9076870031144286797860) (lf 16040911047) (lf 16040911047)) (lf 3228009)) (node (node (lf 88858040197222780681601030) (lf 7895990184446622285868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966907023) (lf 5534689831825006821388) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 9076861052532334362712) (lf 62129856913457) (lf 62129856913457)) (lf 1134999476013858856))) (node (node (node (lf 4764917767) (lf 954855485616750608) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 1135006070600597556) (lf 62125695688749) (lf 62125695688749)) (node (lf 729175) (lf 9076626824669780443150) (lf 729175) (lf 729175)) (lf 8523849825)) (node (node (lf 26939175854093) (lf 7527055294175667142684) (lf 26939175854093) (lf 26939175854093)) (node (lf 466985) (lf 963886876946251860) (lf 466985) (lf 466985)) (node (lf 843877) (lf 9076689879462610255894) (lf 843877) (lf 843877)) (lf 3359023)) (node (node (lf 253979) (lf 963857190132301854) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 8707601867903835865096) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 108857020432432) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506557)) (node (node (lf 22542605918217) (lf 8855301941074556616748) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226405969936) (lf 8559964867118130970636) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16175186156) (lf 1008905279020490804))) (node (node (node (lf 4899086345) (lf 95665967710224) (lf 4899086345) (lf 4899086345)) (node (lf 91882494582086001678942224) (lf 1080963974583681078) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 761931) (lf 738671708118220820) (lf 761931) (lf 761931)) (lf 3326211)) (node (node (lf 1220629) (lf 7896071240443822080028) (lf 1220629) (lf 1220629)) (node (lf 1581229) (lf 666609718919331852) (lf 1581229) (lf 1581229)) (node (lf 1876069) (lf 8560036937906308562980) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 10551960982613777399822) (lf 9297942731852075089960) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906183) (lf 7305739390291907379208) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016824881924623630434348) (lf 1044936275599687736) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 117653516083216)) (node (node (lf 57727649128457) (lf 1080958477025542188) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544200349672429731860) (lf 1062926485121531916) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1135041812513980628) (lf 1135012670153392192)))) (node (node (node (node (lf 1335443) (lf 1135030259721961539) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 7084369478396991160372) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511432038939215151174) (lf 8560262104693537964044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974953)) (node (node (lf 42333143965709) (lf 109959619084304) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322458773) (lf 963875881829974080) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 1098959680724140052) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 84023517546408279781031942) (lf 9298167905236374257692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543153) (lf 639585919246123016) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 9076689887159191650340) (lf 7047274535) (lf 7047274535)) (lf 3473751)) (node (node (lf 55528894341157) (lf 918826691416653864) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285802504204) (lf 8707836055084459556872) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16175194347) (lf 1062968266563715152) (lf 16175194347) (lf 16175194347)) (lf 85770363232284))) (node (node (node (lf 11074183301) (lf 774706000279355408) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 7822338320538517733428) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 738668409583337486) (lf 135804116066455) (lf 135804116066455)) (lf 13872483031964266987576)) (node (node (lf 1171471) (lf 7084306414808068325404) (lf 1171471) (lf 1171471)) (node (lf 135252279746710) (lf 1135017065716875336) (lf 135252279746710) (lf 135252279746710)) (node (lf 15101321431) (lf 9076536757075279380502) (lf 15101321431) (lf 15101321431)) (lf 3227941)) (node (node (lf 3825393673) (lf 8855301933377975222302) (lf 3825393673) (lf 3825393673)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 828753596270444582) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 100617059377319) (lf 7084360466799689891884) (lf 100617059377319) (lf 100617059377319)) (node (lf 122059348295822) (lf 6789068428839538032652) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584194665) (lf 9076861061328427384936) (lf 7584194665) (lf 7584194665)) (lf 864785697394393132))) (node (node (node (lf 11208302727) (lf 1134999473395925008) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622097) (lf 9298059833138968330294) (lf 35737416622097) (lf 35737416622097)) (node (lf 729161) (lf 1062927584633421838) (lf 729161) (lf 729161)) (lf 1040449)) (node (node (lf 44533509398543) (lf 7379508363183486566428) (lf 44533509398543) (lf 44533509398543)) (node (lf 106115288703145) (lf 1135023662786642004) (lf 106115288703145) (lf 106115288703145)) (node (lf 106994141370981130044981282) (lf 9076770944255903072278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 10478164980977407000588) (lf 1134993975972691998) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745223) (lf 7305658325498614562824) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992018976014504) (lf 127550328799280) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506559)) (node (node (lf 57727649128487) (lf 900814491930394668) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (lf 16577896691) (lf 900825489529700416))) (node (node (node (lf 110512261111941) (lf 954862082686615568) (lf 110512261111941) (lf 110512261111941)) (node (lf 3557187603) (lf 7896107289032050409536) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608356753915930) (lf 81369229557780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178761)) (node (node (lf 5704687637) (lf 864776898818342940) (lf 5704687637) (lf 5704687637)) (node (lf 1482909) (lf 5460866824533992112136) (lf 1482909) (lf 1482909)) (node (lf 7315693605) (lf 891802890870849572) (lf 7315693605) (lf 7315693605)) (lf 3375433)) (node (node (lf 12953313437) (lf 9297969753449839362088) (lf 12953313437) (lf 12953313437)) (node (lf 14564270217) (lf 8707691939896383438856) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639757) (lf 9076861034940148318264) (lf 139104127639757) (lf 139104127639757)) (lf 138546787147792)) (node (node (lf 101716168335497) (lf 7896026214343152943150) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564368595) (lf 828739302619283468) (lf 14564368595) (lf 14564368595)) (lf 1135041811574325428) (lf 918844280247222339))))) (node (node (node (node (node (lf 548869) (lf 1135019264605519939) (lf 548869) (lf 548869)) (node (lf 128104447385737) (lf 8265006131814288850990) (lf 128104447385737) (lf 128104447385737)) (node (lf 16443449557) (lf 9076626823570268815372) (lf 16443449557) (lf 16443449557)) (lf 135805995245751)) (node (node (lf 109962438189190) (lf 900825483422728208) (lf 109962438189190) (lf 109962438189190)) (node (lf 64324987297813) (lf 7822338327135587500096) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 7969822183543728963604) (lf 1827019) (lf 1827019)) (lf 3457291)) (node (node (lf 954848892909928580) (lf 7896125283639350624284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1135012671294636188) (lf 7305541231908302716936) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 15638241445) (lf 1071946878650023972) (lf 15638241445) (lf 15638241445)) (lf 3539277)) (node (node (lf 15033680028) (lf 7822284270745919422504) (lf 15033680028) (lf 15033680028)) (node (lf 1679563) (lf 8560181037701221892104) (lf 1679563) (lf 1679563)) (node (lf 132507057627309) (lf 1107994367903793222) (lf 132507057627309) (lf 132507057627309)) (lf 774708756574732316))) (node (node (node (lf 2483101701) (lf 138549404876924) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 7822284277342989189172) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311441748167) (lf 666610813397794830) (lf 119311441748167) (lf 119311441748167)) (lf 7986683961)) (node (node (lf 112710479093899) (lf 116556688949264) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 1080969472141819968) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304989) (lf 9003074038853966594068) (lf 15101304989) (lf 15101304989)) (lf 3473693)) (node (node (lf 118208171532423) (lf 7895963155152276619294) (lf 118208171532423) (lf 118208171532423)) (node (lf 680003) (lf 6124985639985762959368) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1098968476817162276) (lf 7986798631) (lf 7986798631)) (lf 3539291)) (node (node (lf 99517145063557) (lf 9298122875837170237480) (lf 99517145063557) (lf 99517145063557)) (node (lf 14832738445) (lf 8781713103371979554824) (lf 14832738445) (lf 14832738445)) (node (lf 16040943791) (lf 1071986461069115472) (lf 16040943791) (lf 16040943791)) (lf 954849988058832926))) (node (node (node (lf 1543577607) (lf 1134993975837704208) (lf 1543577607) (lf 1543577607)) (node (lf 15973343398) (lf 9298113875234985246772) (lf 15973343398) (lf 15973343398)) (node (lf 9076798001593970114710) (lf 9002749776382260445198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566557)) (node (node (lf 10671480971) (lf 7084324429206577840156) (lf 10671480971) (lf 10671480971)) (node (lf 3825655861) (lf 963882478899740748) (lf 3825655861) (lf 3825655861)) (node (lf 1826975) (lf 1107967979624464406) (lf 1826975) (lf 1826975)) (lf 3227943)) (node (node (lf 5973155861) (lf 9298077834343338311710) (lf 5973155861) (lf 5973155861)) (node (lf 98531217821732469624815622) (lf 9076473698983914684424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 1062940778772955174) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3252619)) (node (node (lf 8486322024707362447522) (lf 9297969755648862617644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843418185) (lf 8707529812508821061644) (lf 62127843418185) (lf 62127843418185)) (lf 7584161873) (lf 1135001675037114412))) (node (node (node (lf 11208417415) (lf 864785690750451728) (lf 11208417415) (lf 11208417415)) (node (lf 35737416605713) (lf 9298113876334496874550) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008925627905638600) (lf 6789077440436839301140) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1024065)) (node (node (lf 10035244958226898321416) (lf 810733703289798684) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105565532881064) (lf 1135024762298269782) (lf 105565532881064) (lf 105565532881064)) (node (lf 1925351) (lf 9076870023447705403414) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 1286285) (lf 8264916056523206393896) (lf 1286285) (lf 1286285)) (node (lf 57729796874249) (lf 891787497708060680) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857723322570) (lf 1108015258624950320) (lf 130857723322570) (lf 130857723322570)) (lf 94568939094032)) (node (node (lf 26940786647049) (lf 8855392013067104190508) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 9076536751577721241612) (lf 14295916691) (lf 14295916691)) (lf 8389566549) (lf 954868679756505152)))) (node (node (node (node (lf 1204357) (lf 1135023662652096579) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 900815591442022446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16443416725) (lf 9002902897670079692812) (lf 16443416725) (lf 16443416725)) (lf 135805928128694)) (node (node (lf 80396297311661228071944203) (lf 1008911876090232848) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11363716797751741415444) (lf 918839885556187200) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510321741) (lf 891794095449096212) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 954862087519248516) (lf 918820094346887196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228309039) (lf 8707493781512778776584) (lf 4228309039) (lf 4228309039)) (node (lf 2007269) (lf 828752496758816804) (lf 2007269) (lf 2007269)) (lf 3391829)) (node (node (lf 303139) (lf 864783495888109608) (lf 303139) (lf 303139)) (node (lf 1663115) (lf 972852292208951304) (lf 1663115) (lf 1663115)) (node (lf 9298240007368015970476) (lf 8707908146763358076998) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 918823944650850332))) (node (node (node (lf 9463472261) (lf 810733698323546128) (lf 9463472261) (lf 9463472261)) (node (lf 129753983254668) (lf 864790092957876276) (lf 129753983254668) (lf 129753983254668)) (node (lf 135804653084887) (lf 6051207674188580175886) (lf 135804653084887) (lf 135804653084887)) (lf 7852597337)) (node (node (lf 112711552966797) (lf 1135030259721961488) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 9298113886230101524552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 738672805482364950) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 963857191810515078) (lf 9297969747952281223198) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369674957) (lf 666607517010395144) (lf 15369674957) (lf 15369674957)) (node (lf 15638257863) (lf 8707908128071660404772) (lf 15638257863) (lf 15638257863)) (lf 3309923)) (node (node (lf 8412526037914533249156) (lf 1080956278002286632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729743) (lf 639588116121894924) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946225) (lf 8707908156658962727000) (lf 62129856946225) (lf 62129856946225)) (lf 86869874860062))) (node (node (node (lf 2617368583) (lf 810740295393411088) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365801) (lf 1008905281033994292) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510288983) (lf 972855590743572494) (lf 6510288983) (lf 6510288983)) (lf 8523800687)) (node (node (lf 11745353871) (lf 9297933718055750565916) (lf 11745353871) (lf 11745353871)) (node (lf 3825639465) (lf 1135019264740130892) (lf 3825639465) (lf 3825639465)) (node (lf 15101321433) (lf 9076626829067826954262) (lf 15101321433) (lf 15101321433)) (lf 3391789)) (node (node (lf 1261056277933637640) (lf 954849990877544478) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 15503909063) (lf 7305649318299359805448) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 972878680487821360) (lf 132506789388489) (lf 132506789388489)) (lf 3219847)) (node (node (lf 1384489) (lf 7822284272944942678060) (lf 1384489) (lf 1384489)) (node (lf 53331750363153) (lf 6789077436038792790028) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107241) (lf 864790095440904244))) (node (node (node (lf 1140924423) (lf 864786790262095888) (lf 1140924423) (lf 1140924423)) (node (lf 62125695639569) (lf 963870384271835190) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159866671304) (lf 6125057704176870785044) (lf 123159866671304) (lf 123159866671304)) (lf 794689)) (node (node (lf 10134659219) (lf 7379562406379015110684) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 1135039055949430896) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 7305658340891777351716) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 10551816850382935736334) (lf 7822203205952626606120) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14564270279) (lf 1062924286098276360) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 8707755016679445807160) (lf 68727060930605) (lf 68727060930605)) (lf 105564055535632)) (node (node (lf 57727112224777) (lf 9298167914032467279916) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771796639890) (lf 76971183046668) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 112434676543674628493180980) (lf 1008911876090257472)))) (node (node (node (node (lf 1335431) (lf 117656200593475) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1008901982499110958) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 1062926485121794060) (lf 47834326425623) (lf 47834326425623)) (lf 7986913385)) (node (node (lf 1155085) (lf 963880277192015888) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 954868682575216704) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 972858889278717972) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 5838725143) (lf 954848891365916700) (lf 5838725143) (lf 5838725143)) (node (lf 8523341871) (lf 5534662808028219293704) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 7969885242734605287460) (lf 7449944167) (lf 7449944167)) (lf 3359063)) (node (node (lf 1351717) (lf 8855337967672552390696) (lf 1351717) (lf 1351717)) (node (lf 12249052440094493458444) (lf 1098953083654373384) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13503584177088541573222) (lf 9076870049835984470086) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 1008892084880957468))) (node (node (node (lf 10000375941) (lf 1134992876326060048) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 8855337974269622157364) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804250415255) (lf 738668407435853838) (lf 135804250415255) (lf 135804250415255)) (lf 860217)) (node (node (lf 918828892453707914) (lf 138546921832464) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968320663) (lf 963880279876485192) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 7969732112650693017622) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 1543675913) (lf 819742002056183838) (lf 1543675913) (lf 1543675913)) (node (lf 125358017413252) (lf 9002677715489687502856) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040911015) (lf 828753594659766310) (lf 16040911015) (lf 16040911015)) (lf 3309929)) (node (node (lf 88859811084653856798556166) (lf 8264925065921484406828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040648847) (lf 6051198665889813790732) (lf 16040648847) (lf 16040648847)) (node (lf 7584211025) (lf 9076897081329353392216) (lf 7584211025) (lf 7584211025)) (lf 92369916510248))) (node (node (node (lf 4765048839) (lf 963862685005709328) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622121) (lf 7379562420672666271798) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973385289) (lf 891790796914212878) (lf 5973385289) (lf 5973385289)) (lf 8523849793)) (node (node (lf 44531361898509) (lf 8855220867485170778140) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288719541) (lf 9298167936022699835476) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 972859988790345750) (lf 876645) (lf 876645)) (lf 3178801)) (node (node (lf 221195) (lf 9298167906335885885470) (lf 221195) (lf 221195)) (node (lf 48933703852103) (lf 9076536749378697986056) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110461608) (lf 1062958370958917680) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539325)) (node (node (lf 57727112241189) (lf 9298023798844391161900) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078755344) (lf 9076473701182937939980) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16175186152) (lf 98966986276916))) (node (node (node (lf 4899282953) (lf 864790088797028368) (lf 4899282953) (lf 4899282953)) (node (lf 91882494649641645491159056) (lf 1135007170112225334) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 778323) (lf 8560027921910960783380) (lf 778323) (lf 778323)) (lf 3449251)) (node (node (lf 1946329107) (lf 8265006121918684200988) (lf 1946329107) (lf 1946329107)) (node (lf 1581213) (lf 1108015258624950299) (lf 1581213) (lf 1581213)) (node (lf 7315726437) (lf 8707610890496253411364) (lf 7315726437) (lf 7315726437)) (lf 3260743)) (node (node (lf 10671546511) (lf 7084360464600666636328) (lf 10671546511) (lf 10671546511)) (node (lf 119310502125705) (lf 828737103596027912) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623227781164) (lf 1071957873766563896) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 123151745310736)) (node (node (lf 57728185999369) (lf 1135001672554086444) (lf 57728185999369) (lf 57728185999369)) (node (lf 102762974726248130400632852) (lf 1098955282677366796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980596) (lf 1135012667535679552)))) (node (node (node (node (lf 729663413244969092) (lf 123156242088032) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926672416781) (lf 9297978767246163886132) (lf 59926672416781) (lf 59926672416781)) (node (lf 103366625961301253300994070) (lf 9076770938758344933388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 974937)) (node (node (lf 42334217707533) (lf 1008918473160097808) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296204436) (lf 8855446067257749012544) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389369885) (lf 9002983966861419020308) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 100615985488019) (lf 1008892086894460956) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047669808) (lf 7969633025762309292040) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986864231) (lf 972867685371740196) (lf 7986864231) (lf 7986864231)) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 8855392010868080934952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906480331) (lf 9076770936559321677832) (lf 15906480331) (lf 15906480331)) (node (lf 132507192090799) (lf 1108004263508508752) (lf 132507192090799) (lf 132507192090799)) (lf 864780749256523806))) (node (node (node (lf 1220741) (lf 810734797835190288) (lf 1220741) (lf 1220741)) (node (lf 91276186993368266130636814) (lf 8265060178308352278580) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798002144061571270) (lf 7969732108252646506510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1024123)) (node (node (lf 25840603766799) (lf 7527028272577902870556) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107986675685179542) (lf 8855392030659290234956) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843423) (lf 8560036930209727168534) (lf 1843423) (lf 1843423)) (lf 3260709)) (node (node (lf 5972877321) (lf 9298023791147809767454) (lf 5972877321) (lf 5972877321)) (node (lf 47833655336967) (lf 675614716265152520) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 100616656707719) (lf 7379508371979579588652) (lf 100616656707719) (lf 100616656707719)) (node (lf 130855441318030) (lf 7305577262904345001996) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695729) (lf 9076897090125446414440) (lf 62129722695729) (lf 62129722695729)) (lf 864785690951942188))) (node (node (node (lf 13355786375) (lf 92367432777744) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446959) (lf 900819989488533558) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622509781) (lf 8707908115977032499214) (lf 123709622509781) (lf 123709622509781)) (lf 8523751521)) (node (node (lf 26939175837705) (lf 7527082315773431414812) (lf 26939175837705) (lf 26939175837705)) (node (lf 864792845495992488) (lf 9298167937122211463254) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1892581) (lf 8707908120375079010326) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 1279072873654468628) (lf 6420241649148895789096) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 48933166964745) (lf 747672310303211528) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 129749620490288) (lf 1925227) (lf 1925227)) (lf 89620666875920)) (node (node (lf 31338833174537) (lf 7822338316140471222316) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839167571) (lf 738667310071709708) (lf 5839167571) (lf 5839167571)) (lf 16443662547) (lf 900825483422752832))) (node (node (node (lf 92368171745412) (lf 1135006070465789968) (lf 92368171745412) (lf 92368171745412)) (node (lf 7717953587) (lf 8265042170506912530496) (lf 7717953587) (lf 7717953587)) (node (lf 1827037) (lf 972858889278455828) (lf 1827037) (lf 1827037)) (lf 3211529)) (node (node (lf 46732801187861) (lf 7822320292945868685340) (lf 46732801187861) (lf 46732801187861)) (node (lf 2072757) (lf 5534653800828964536328) (lf 2072757) (lf 2072757)) (node (lf 7852564517) (lf 90165322580004) (lf 7852564517) (lf 7852564517)) (lf 3408201)) (node (node (lf 15100797085) (lf 810740300359565352) (lf 15100797085) (lf 15100797085)) (node (lf 15638012041) (lf 9002839845076273135624) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091621) (lf 972886377069412422) (lf 139104396091621) (lf 139104396091621)) (lf 10939777040)) (node (node (lf 128105521160359) (lf 7379562416274619760686) (lf 128105521160359) (lf 128105521160359)) (node (lf 134704738771155) (lf 7969822179145682452492) (lf 134704738771155) (lf 134704738771155)) (lf 2023543) (lf 963880277192015939))))))
set_option maxRecDepth 524288 in
private def p24300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c2764cebd1da13b0e69084011a2a14047618d0f1d9233c47698021004a39dc75e8c751a3e0ea419d840f1db13b4e2948e409d93012c19181950a6238440ff8cb503960acc6948e750c3e1bcc68f874d0cfa3afa761c04b0c72347c75e80790d0a1bac37d8ec90c72347c7618561027a050c65a8c75086e37fa2b0c2b71d9910066908d230802158468f8ed319e2012421d86830e521b2476b82a1009206442978edb1a52149c0db8ed51a4a08d467f4edb8c1a177476cc62b1a4d10ee2978079027e05140108e77196a31d41b8850506720cdc1a983e3081a0e8421d848a9daf01240c886830e521b240dc81b50a46349476ac3b7187a08cc67f4ed39a46158468f852f1da63abe7578d0e9da7348c2b08ed18292347a767c6a30d5d1586297837506a610d42198cb51a52011c75f86850d061bac39487410d92158467881910a4e0ab40dc45618a5e0dd41a984330ac234a2759c4351d9915860ca86211a1e07fc0e4855b046216b42d28d250ac2147c2cc44019a46348468a84011d663482766c13d19693aee01f8eba9d97064429481b89d931d146784ec58a623842761c6211a513ace75e8eb31a5214947204eb39d6633c40258ebd00f21a0c39486db1d8632d476282b31d8f04f46874ec58a6206540e581cd03fe08c467f85c31a1d3b0e29881951c220adc68781cd046233fc2e1c5c31d830c7413b4eb380963af475980789d7b00840128ebc9d7f01e409b80211d7b31d420485051d770dec19c4eb9804a390275bc1771879100668f86391a1e100467885311d5d100668f8d1508023ab467f86391a1e0ad4294819100960c8c0a2845518ea0d1c6f486f902ee1ca461e86c91d5308cc0db44019a2a14a40c88d1f009634a475486f90de61ca43a686c90cfa06e403c82a1055a05140108e77196a31d40b180ef1bd202ec0998179080210fa75ac6f91d2606da759c6851d631bac37d87449d5f3844756c13f19693aae0a48d0e9d530c8c2928413068d3a9e005850f1d4b101c19c4ea382c6002c00a8ea18812041a74fc6291a4d3a7615a84370c1d3a6e2998e998c523a5e6b48d269d2b002c00a840b0532042a749c7290d913a4630e8d289d1f13b42d54431886210ac2454e8d8d7e001e7118730800b019c67880691a2a14a40308c3d0006000400280070466399c0db816d0d961bac37d83470822104c09884db856a34a226cc4db09b23a2e11a81b69d1313b42fa4e878d0a3a1637586fb0d7d0d0e1918342888b0dcc7134443888612142224e838bba3a0628784f29cff143c2038e289cfb00dc73dc1631c891cfe156873e9cf318ec3178d0f0532349a73bc02700462f7a73ac52508360d1a739c7290d0539c602d80849cdf14e4736c05f06a539ae28185589cd3013404680088e7f064439f4e67832208cc0db80c11ccb1b1c731c7470d25398621a83529cbf003c005812c9cbb002c097473f8a3a014c0dc46998e7e1a6272dc2090bfb0e04044413589860d2c21f4131826a005409845f9870e0ef22c9c0ef0209163e2fe84e30bf113862c984e10b1d1b463a186d09cb317a42f58a94848308541204e578a2606c272ac4010915394e04880b09ca303bc0974e4f89be13842d547398dd61ce26edc50b1bb539363a686f30d7d067e0c7802b0442067a725c0ef021539262b185908c270244068460f8c1e13a43094e47832a14ec0e646e58e961b92722c0910165390e1f285e29c83012c7164e3f854a06e23a2c5290d7f0c8c1a245ef89fe068c2f786bf0e7e1d1271ec03f020d38ee0ca853709e538961ad8e249c7312fc1de4e3783fa14dc02e81c89627038c0728b129c6b38d443f85e710f938d62f485eb114938ce1fe8e288db31d1c36c4e318a8e06dc6e587309c571d3436b4e259c4a38ac03c4e2f9c461c22716c323068a01e43798e2b8e9a19f2388c74b0e2138a61be8e27806a0ce2712c32303221b0c37981b90c0a0d1a3a4c37b0aa919de33b874886830c8c1a04e238e9a1bca710c18f033d387e02d80808d171a2c35e45f18bbe122a05dc0ef020d02de05b800d017503ae1e580ea88eb0554188811502e50e762f985f109e50e661cc8475073938762108e1b9bbe1ac270cc6630ca62baa084c109001e043a70bc1930066144414b8203035d0226044800b010d385601f83348d3f1d2c34f4e138a0a0cca708c195056207fc0e54e0f89f6067a706c43306a5382e0c584a70309382625483aa9c0705dc70180d09c0f00fc702c40f0215380e00c812e9c030dd42eb4dff81de04ca6fec1930082007a6fdc3e3091537e628583a5067537de254848a9beb1aec3994df38a26010419b4df182ee04b400c80d08d771d3c35d4d698bba184228cc5170a3235a26f7c5350a7a091a6f6c53b039537ae0ca81cc9bd303bc0964de7870e0f026f2c0cf04911a2e3a3868a9bc717742fa47178eb61c5a6f0c6a30e551b3e3a886ce9bbf19dc38d4ddd8dbe1d2c3524ddb8ac6162a3a9c6df0e961d4a6ecc52d0aa9157626f860c8ab7156c26f855c9baf19e43aa4dd58dde1a8e3a886a28dbb1d4436e4dd388960f7c1fb4dd182a6127c0af467b8cf61c5c2104dcf8a1e0ce26e6c6b91b971d3436146d58eb61b526e4c0ef003d1ab63ad86ac8d6b1cb435a47598eb61d6233cc6790d51371e0a9809b02c203ac34ac6a30ea21a526e2c38d0775) (q (ReplayFast.packedGroup 6 0x2d440a1846b081231d2002cd21010e00140328c3d00be2d440348cb500d633c40218ec319fe06440ed80d904663afc34187290d923aa40da8527054234a4152c4330c1d00160438d211a2a0a94002805d19e2016461e8cff0466010c02d8cb50a52064410483231cb6347c20a83470df21ca436481bb055a34a429685608b2f102471440059a42021c68a859719e214a45a882a51d6233fc0308c3d0086076c06c8ea90d861d3433e80791d7a001468f4ea98322076c7544eb199fe32d45a88eb1027e347c09b8c7501be3a8c5ef4eb196a232d409f8d1f1d7a165c68a8cf100863b6403c852906461a1434186eb0e521bec364834702323b2a750ce0b03163a4e25f84d28c331774305459796a2019c65a8ec300ce32d415281ff026e31d474a85971a4e0acc76a459785260b8a152cd15054a343c02d8cb50b2e01746788059187a016c65a8043070202240e786191cea33fc69480d51dd5186602e8cf11a1e016c65a82a308030ae444142a59a1e34545a88ed11a1e010c0058ee700ce01846788c3d028631d415280d31d422f7a152c52903be064475e8079054a1a0c6948729086e1b242048ecb017611a4150817f02610a9e1518eca810f34842008b51010e0de473483791a1e0a9c7308d1f1e260202153ccb51a1e0de426d412d80620202043c2a708022d446908d15010e082403f86191d8a33c40968cfe8c3310045a88d21054e021c104807f006231d472d8d1f027632d2043cd151a1e3c3c6878087196a0c8c0e7820119e233fc0c880570a5204b404083810c323a4c1a386f90e521b2476581b7054208cc75b8de89d271044678805701de3ac409946199a1e3c4468f412d8a52015c0c8800d001e00bc5ef80d5187a05dc068812d0e8a08c41508e930df1021e30c8f07010d186602a8323039e0804678852905463b2c36586eb0df60d1c20a8d1f0702136e78a8080854f10045a88d2109b614bc1bc8353054e398421e8d1f1a523c6c68782091cd6186278dc52f06f20d4c153843d1a5239843138d1e854f0a9c78cc2091db50a9e65a8d0f0b2e343c65a83791c1a0a9c78bc0851e2b00c409c8c74854f32d46878d29054e080415f88829e2700c4788c14718e93c1e1c085978282347a26dcd15064610045a88d211e0e08247888cb51d8a33c402b85291cd20e0468f807f001e00bc26d8bdf068e1bd43a386930b2e397c0b68177187a33fc04682330181165e15a85969e23082473483811a3e3c3609d8f0c8d231a4437a4e698412022226dc4110826136c09946918e8e1a4c0604675843e348a338c52900ae0644191808d046639a433a86730ce21bac394874f0df61b2434883470376046c0604f079a2a343c7838f0f81120e0468f81471e1b31d4785c03100fd3c1e68781cf040233c478383811a3e14a402b8323059211547658eaf068d3c1e68782d305a23c1a784c0c31cc61bd2749ce9303753c1e43c82f3110d3c16017807e9e0706dc13b8e2b9c561b0a742c52900ae3a12780c02f01013bfe29882010ac30dfc72544019a4215842004ef380763bca77eccf11d0a3b2a77dc32105260b9a77cc437056a04c277bc299081617ea77ac2b505c905e6250817909a513660c884d89ddf04f40a48cb51cc2347a708c1630165158603985611dde2f7a2b0ce1119fe158468a8ef5196a0ebc1da8e611a3e051463a850500760dc419b8339074e3952730c52f1cc13bd6297813f026e347c63a83751cf60d4c1c383b5084e122c202c4d1080a11ba730c3751cc13bbe06f8cfe9c2330f406c8cfe8ac338442b08cf09ceb0c8c1568e751d963abe74986f88ac315846948eaf19fd3ac61508eb11d953abe0c885250096036461e8ef50df21ca43648ecb036e0a8415682311be232d2708ccff01be2f7c2988eaf0a623bbc6878e11196a04dc63a803702c61024149810e9deb149435f4ef387520cda776c3a71d5b0e84245456199fe036461e85611a2a383468f8eab027e32d421e82b502ee04c22b0c56119e23bb468f8cff01b2037c61e8ead17bd3bc6261848a9ddb3bb467f4eef827a050c65a8c751d4303bc01b81631d413ab6294804903223ab411881b71d633ac43654ead8c2605dc7564eed81be3bae5ef850506f600ec19b8339074e0e841fe848b085e3ba6267846c9c1b14b41ba8e0c8ac30654296856103960acc15b8ee79d9a343a772c5210d7d39ee01b80d91cf630f22b0c1ff1a1e14b42b08ee38bba3b263168d268ac315843064e859d0a1b2a152c049054a06e4361874d0cfa3b2403c443b80f2052409f8145004239dc6878cb518ea058c14c85928803348421d84009dc318546934edf826e32d276ec19503953abe68f81491d5d3b6e29783711c9714142ac4e3f807e392a21dc43b1a1e38fc6788ed983b633fa76bc40f053217ea30cc6191a4d3b5630a8d289c7f14c47088cb51c7e3b0e09f8d1e9c7f04dc63a851f8812141475d443b83e233fa200cd2108023b0c28f8d1f0876165e30f8d2889b3149c71f443b8a3e347c29785010b2e33c4024843b0d0a1a0c37587290e821b241b885550b5a173c6928cff0a46136411a85988b2f14bc0ca85971a1e07fc769c2b30395165e768851f8a5e0dd41a98435086632d40238ebf0d0a1a0c37587290e821b2469485010aaa15642d685cf1a4a33fc327851f0b2e188426c8d0f03fe) (ReplayFast.packedGroup 6 0x2341908bdf05c2059c17d80b084e7012c00283610a360c8c1588067032a1b1420883470de61d3433e86d718ea03bc0258405086209cc0108e770126007a36bc04b000a0d840fa802500f2036406f8c3d17be05dc0b3832103091b160988177187a036444b88830c0a1b0e74e8d288313001429f8213041e06241d184331d2116fe30b8d268abf0d4c217c433054b0a94694418996a204dc63a80470222001429f8213041e07d468a83230a360d840b48409007e0e8c2088463068e1bcc3a6867d085e136c03c8e7702c6043c08382dd01e20624262844689b700fc0ca80d901be30f45ef8063012239ec00f83a7074203c4778442f807e102400281f5085e10a426d80791cee058c08782dd0319136e06f8bdf1dda39ea1d1c0051d22001429d82b31d3105a60028d1506c2146c19181f509b610441a386f90e521cdc1d1855f004239dc2048e1506720ea427a81691a45157e0028d150a360c8c1b08411068e1bcc3a6867d032a07d4204807908de036406f84bd187a2f7c2238063012200dc1f5801e8747136c202842f0852122c1398e7708120e8470a4273800a146c191836103ea136c20883470de61d3433e86f90e521cdc03c80df17be39ec1d1827289b70014235840b1d3d10e634287390a8d0a9630e800484e7348c27b81698b7e151a043c4091c2a11bc25183c2800b09cc0028b51010e3c64690400589b63b6469080870a5e00141aa8169196a01a41a98e61098610e468f85050abd05a60b484db055a34a4761816905420a9404341699a4233fc28281688d2701a473041699a42021c297800506aa05a468f813f196a01a41a984c30872157e2af85c3828a31d22b0c3b5091505a62b08d29010e09cc0b48069196a04dc63a8e951dc105a626d819100921584694852703721b2c3758741000a0d5469080870a5e15542d683531cc2130c2138cb5026e31d4202848b075e0eb461e8d25046605a22b0c00506aa3484043852f0cea32d476184db009206440438d211c1a170c0328561036919d6034843d06a5170e36387470d26136c0248d21010e38340348065196a30f406c82330186023409b8bdf1d4631d226dccf1010e348413981ff1db509ce13984db18ea00c4043800506aa09cc2cdc05f0101136e26d8d1f028e343a26dcd21010e09cc02f8e6109b515861198c3c84e7343c0438b5104e62d446878d211dde021a2afc03f06720cdc20683c284e701a476641698c9e166a043c087008634541918d210cea2d4402d805d00b232d46788c3d032214a40b4852b0a5a3494694823d08360ab436241698cea2d440b48d21041215820b4cd15010e19d45a8805d19e214a402d8cb500860c8c6908d0f19fe076415386cb0dd61bec1398d1f02d214b475b4273810e016c0a08cb482d333fc043867516a20174678805b196a343c68a852900860c8c0ec82a70d961bac37d8eb71a4205a42818ec882d3021c33a8b510086345402d8cb500ba33c40ec82a70d861d3436b86cb0dd61d0402c8c3d046614a400b800b002600141aa8d210aaa3b8c2d684f30abe166469285cf0aca348c305831d0b8610bc214827301aa122c10b8bdf02d202c233ac0870086002c68a800506aa34841af8d1f0a0a147c19b833918ea12a41fe86750a2a14c42958cf11a4a064467f81db046a04dc0db8cb50d8e01843a38c3d0d260364061808d17be0e8477346759a2a00141af8d1f010e002c690850506aa0ce41fe83370952147c63a80430ab215540e785ad1d7e07fc67f8cf10a5204dc65a8061187a08cc06c8ea90d861d3436b82751dce0e841cf867517bd3afe0438d15000a0d541af8d1f1d4e349c3168d0e8d8b3b540dd43c3870e122a1dfc3bf090e0f0a043cd15000a0d5469080870d8a347c1af8b5104123af601a80848e7b1d1c39e46c59a42396c5a88d21000a147c63a86c50a6233c467f81db026e32d428a804b032214ac6928235036e1b1c3a386930a0a0d5477f803b17be037c75e816d02ee30f404680c09d7b00141aa8cff16a2348428286c50a6233c42958d250a3e31d40ed8137196a3bfc00785150096064411a81b70d961bac37d8ebe8d8b34840028b510a0a33fc1aa8edf0d8a037c5ef803b1dfd1b1667f8b511dbe348400283550a0a15640ff8cf10a5215542d681cf1d7a012c77f800f00762f7c7818c3d04663aa40468ed10d8a399c18d874f02da062c344812f030a117c0ac8e130722028a781c00f19e214a419181771cbe04bc15084111daa3b2a77fc337067212a41fe83871dcd3bae71582749dcf10c4774848a9dbf348428f8edf18e9021e68780870c72347a76ac6cb0dd61bec1a44ed183223c0a043c0871a293b1e01880848117022c06144d982ee04ba043c08709b22d4400283551d753afe191812f08220d2275dc0350101136e687800506aa136c65a4eb79a52106c1a444d999e2343c67f81d900ae00141aa8d2100da082c2ad85050b5a1564295852d1a4a34a411a84d90d861d3436b8eb706720c7401d827701be2f7a75bcd0f08123ac60a18c74810f3ac40438d1e9d630014690835f1dfe2d42043cd0f1a423adc0438d291d62140c30d8d269d6f32d46908d0f000a0d547638b5104023c5a758cd210a62343c00283550ab208045a8814318ea102475d46e78eb61b9c17840879a4214c40ca800506aa10dc15b81cb0402))) (q (ReplayFast.packedGroup 6 0x149e2938e248ce303543384727809e399a2f7c18f0bdd1bce01b86f2885f1474217443b8a4210ea392c0611be11c8e0308e02839b01140e6472180923aa2378c0571ce90a9e02b82a68dd7063c70746498a0a1d220afc15302bd05be0aa816e82eb05540ba41bb8c7e19220d1c18f034506860c781a082c3054c0b0415b82a6056a0aec15302b905ce0aa817282e305540b84191832206ea0dac19103690d1e1918346836f06440db46518c8219421a4c32306911ade37886b68d571bc4355468d8dd61a32004c72900111be639486f8811f1d0c04747058e861c12380c7430e011a5e3a186968dbf1d2c36f46738ea219ca343c75b0d0d1b8e3ad86e28e171d1c38546898e9e1a2226ec72f09b911f6393847c8dd31c9423e46878e4211f2339c72308f90bc637482f0811f1a1c04740098ce60022365c0511dc91b0e02d8f048d0b015c76546758326395a29cc1951c6d067e27e819e887b015c3a241c9832a07220e3c195038d06c60c981b0835f064c0d741ab832606aa0d6c193035906a60c981a8880b019c34241798a7219d20b4c0671d89021e028805718690016002843d1a2a05a402b8cf1010e101402d81790d0a3a420bcc43d1a2a05a402b8cf1080a021c0fe81791a1d165e1f1843e887b021c002843d0b2e347a21ec405000a18ec311862f1a1e34a4693843d0a720ad46b44405810e32d4202805d0d86343c09c8c75025a1b0c6878cb50282347c04383770d96015468a46c38d86347c36580870d86347c20281fd196a015468a837701111b0e043840503fa01747868cb4880b32d46788405010e014c361471b8b4a175a379c163020a1b5e00c80b08d97021c361c169000a165e0c48e90885f0774379418986ee10cc7374169810e001468a816903120d7468f8e7f1a4e18c430b86c31a1d0626002874d19fe001474888830312343c0b480051a2a146c0438741086e0ad467881dd0de610ba0c4c169000a345428d82d505923bf40bcc0050c7605e468f4169800a021c65a816918ea04ec0c442a582da062a0b4ccff010e3454002816906ba062638d8d1e82d332d468a8005031233c40ee8e751a5205a427a84f90b2e349c68f840f0bba39e42fd41699a2a00140ee851b064605a437586cb1d96046436b41898312343c043874105491cb62858ef28d531aa4178872d0dd1220e043800509f239fc693474d8c6a347a3a0c05d03fa09ca312c6eb0d9505e63128d290a7610dc0bc473987160eaa2cbc08709ea165a38dce7f1d3d1c3e1c383aa8de7064411a85b51c611b5e1a386f90e521cdc2e485468d8b00d41be8e708d1f158c6e24685832a0adc6f64007800e151a0b2c3870775043e1498165021d09ce0ca8272885f10bc69246838ea21c3a2e1cdd5063d10162028d1e8b130e342c445bf881a39522afc191047a06da26dc5b10a8d06e60c881b8810f021c67f434586460a841a28eca88770644772823d1d6910be74d8004868b1b2c37583448827034c03c4179856e05e21a2c6fb068905e600286311d2d05a637d80050183146c35f408796a2021c060841102d23454002813f196a10f40bc44058c6a00121d1c4d70a8d05a6002836903ea0c8c28d804b068e1bcc3a68149027e051433e8d0f196a31d4077862f1a4e0a6421d80df17be00dc0b18104818300145a8808702d2030409f8cb500d2051463a8dff056a05e63118d288193032400f4169800a2d4404384490a7e34541c180c102d2083c00281f506d2264c2098d29082a32d415a84490262113c226899502f226420b4c5c3027e32d403382b11bfd03065a88eab010d02ee0c88e8a810f05a468f8b5101820d5405d842d086a109c65a8137010e31d205dc42f16a203041aa8d1f017610141d18c74885f2d440b48d1f1a1e3acc6878b511d6203041aa8d1f080b102423540c196a2347c05d80c118ea050c68783a3826e32d415283211de9072e20e847d0e361d2c39240c182d2347c2178d1f0312343c0b48b51018232d403480ef02660ad415240c1800a011c1d18cf1018213a426f85391dee16fc69440c1800a07d420281cb00f203640608c3c8397001428e86830e521b2406081ca880b39dc751836f0abd073628e8ea881830194060416982d2347a0e5cea9187905a60c48d0f02d233c468a800516a202ec0e58cb51d22012c002851b03ea3be477a8177063630f406c82330b923b420e5c1891a1e05a46788d1516a2012c002836103ea39d4694813718ea3a7c0e2c5dd0a1e3b5a0b4cd1516a2012c00283610a360c8c05d81f5032a062468781cd08220d1c37c86f30e521d3436d867d02d232d403382b10dae072c17281c518ea14dc18d823109b634942da827682d3001468a851b06462d441b0804b039a10441a386f30e9a19f40c48d0f032a02ec0fa8111026e31d40b4846109b600fc03c8e771d46058c08782991a4e185c69482738a763b4a0e6c1890746343a0c4c637000902ee002853f041e062465a80670176059e29e843501830dbc1a940bb800a14fc1098189196a083c033819516a207d468a83230a360d8402582730182104423083470de61d3433e86d718ea03bc01f84db0176007c03c8e7702d6024c21840c1809600141b082b100ce065409981310032003c077816d18ea1b5c342867d02ee1bac3a68c3d0df61a3c06c8ee51a4a14dc0e682310182) (q (ReplayFast.packedGroup 6 0x1d2e0b6874b0321155e29585010b9e155a658c0d70c3a2f9a63bc6350c72344a637c37d06e6345a622cd2b188718dc6884c3d8946134a5efc0c5022a06423a6c4c9030d0e9e1d3833a8e93016c03f46f9894a1932319c7291d25184634386a08a9b06d41aa81cf0df20e041bc854d04121844676863919e518463a68c39187e30ec3198627188e31242ee87490c211d36027874d1a2e2f7c680474d8e9a31dc31c8d0c8e9b18e467d46f9836a073c1aa86f9188233d46818c7706e634623a3ce0b09a6062a37cc1b5188600140da874d039e0d5402683730df233ac67780dd0b96146c35f86f50e1630f41ec46f9836a073c1aa8635132a1d4436486f9087a1d1a3a6c1b50e9a310e31a875b86fa30fa3a6c005036a0dcc0e783551d161d6c6758cef01ba1d3461ec37d08b632d23adc0050c6a14740e7875b054204c40b68c3d132b0df4680475b86aa34543a3c37d1a2d119e0b18108800f1afc2d9800688031cc41d1ce23087906d60028e0d036a0e8c02e8401185e3af402e8743187601540e7820103fa310461c8c370a36172c3a287310e6a388c3858347082a30fc7808bad01c600d409c8c250812119c19a84c907220f6a3a2c54709f218ec6238e7f187d10061d1805d0802080429881c90ab61564280873f8b4a1752200c401011110be71783d48803001470681b5074610040fe873f085d1bc628d85cb0d7e1bd422d8dec885f33ec0a08d0319f6340473f86311a11100602e8ebd197201743a18cb30a36014435f86f50e1607f465b8caf01ba172c3ad83d8874710041d18e55187630d47068c2f036a02240e782090de110061d181b51c1a001404481cf041210044ca842f19d61cfe06e8744885f01445ef8e7b19f510061048e5508010e8e1d18e0d186a06d46208c37085e0012363c1b91d5e0d1a217cc2f0b9610bc61d81dd0a3a1b1c21e80e31c462eb4398854709ee1cb4621442f80be10ba363c745185d10be0ee851d00a639bc6ea8c49188a1cfc11a842f0d8e135c3a346f19cf630e221dc40906710e8e04483a3036a38340028e8b009a073c63780dd1a0633f4675851b0876345421e86f11a0e0a847118d0b0e6214cc6b48d0909f2171c2a34c6f8e8a3a2a3a4c2a11a290e8e02f8ebd00be0d4c28a8dd5036a383400281cf0746017c040802f1c061d1644b811710861cf6263817a8b3308cc0db43a3997232b465d804f047a16cc0db86c71b961cf439883a30b3106d60448e0d036a30bc00287450e92147c6128209027230e23a4cd27188239bc73f8c490c2e311a0dac1b50e9208040444749836a01743a187451c1a00147128035010a07f43a484671d220cd23a4cd2908121d220dac1b50111171601a83d78a0a0cda0dac5c51a421d147068005039e082465883d7036a037467d8e7f0c5a34221ebc20919da147c09c8c6e836b00147068d21039e17141048cb1009a06d46868cfb006a141429482331a3e173419b81b71da20e44363831b0e160f5a0dacd21039e17141048745000a3834658804d054606d429482a70d921be41a48cff022e347a67fc51f027231c20daccfd0466173418e81b4996332cc6588cad195e014429480dd0466173467f45c5811234840028e951c1a38940e7804d1a4a08cc74b81b70d8e1c2c36c80dd006a02040098e99011a39dc2e28ed104ea0c6c10b80b50722347c1ebc16d031613241eb4e999d2e037471b4e978a3a14a468c4e9599de0d6467a4e91899e17e23a4c1390e9139de5f1835917b934863a2805f1baa0d4c26f8d209c6f08cc5a84d21806a0cdc1c38ee9078130f606e8d1e8e8b00143a28c3d1a4230fc72a835718751d1601a805d0e8602141008744987b001461e8e0f1cd21d12718c52d0ab1383e01a859a987b00147068c3d1cee03747078e31009a38dc748835719e614a41538d1f0d921be408b83489d23050468b4c3d806a017c3978c3d010910066868cb319de0a8c67e80dd080126560288cb1195a26546574cb7996e32c431d8cb89d1732b40278cb3197232bc0ee8bde9cf70a8c68a4e79812602ca73bcd0106ae33f273ac2011ce301740414e678a5a1862732c19501e6007a730c50b0e1d395e2078dce9cab017c3974e0f9c6e383c1ab8d0103b233ca71bcd0d06ae3442718ccb706ae32ca715c38b0129389665c83591965383e6778d0d03b233f2706c0351c3d380e06e80d717b137fe620862318911d363a68c41187630d42e58df19a4610f23a6c74d07b21c246e58e231be2346421e8cf49be31d44677808701811d4602782330a3a06da3a6c7510b9633d42948d1f0e9a34526f6c70b07b1375629a83529a53344c1ac8d0c9a4f31041ac8c3a8b8b349439685c49a4b33f41ac8d029a4738bc1ec4d21987e0d8c6204d1f809e08cc0db8e650189345621e8d0f9d5e1a1267fc31d1da106d613b8e2b036933c6119808d0a522d4265ac087187e34045ef8cf298ef01445ef4991932210f263ac50b066d17162e585c51a5d31ce2428489077930f610687430e892f7e21e8529046626425a8c0c31cca06da3a2c7451a2e0d646954995887a14a411981d913231bec31281b6910714dc0e4472988fe1ca23adc4c908d91d4667e85cb1a311d3e25f85f88e9b05b43a5c2a102611d2663b835918e51d1e39e85988e8b0d8c1ab8d188e8714f41a9472f8a5e0d4a394c4830779) (ReplayFast.packedGroup 6 0x7d46de850702d206bc6728295010704dc65440538522020a026c04d03ca014c04281cf1ace0e046de81dd1a96017478241e58e4e02160268053010a365402f83771e010216029802f009a0a8c6be80850a3614a46de8d4b070208247384085809a0a8c6be80851cb636f2042cd6703ca021402e80591a96318c3a88dcb0e621af2042c053005e02041be804c80a702140e782a31afa07f46a58d670802339402982091b7a14741018d33184600ac10d86eb0d72372c2cc8c63036e08d46e086bb0e6607941db8d950d7b36ac29cc5cb06b2151a042cdab1846013429c86bd006a0df404246bd9ace038c021805f00ba01646ca8d4b19e2318a29ccd67009a00d41be808500ba352c0e881dd1a6636f4283855b0ab214ac2ea44019846013436282a31afa359c0e78203041207f46998dbd1a9613ec10d851d07461ae435e86bb1b961b64399875118c636ac2e580e30a8e09d41ac86c28547013449383810a720a8c7068ce4854704446b38dab0802308c07189270586081c1008d33045e352c15f821b05462192200c04d124e0e040178e1f19ca147c20046278802339229cc04d0bfa249a200c13919510e8e015821b1c41079602684f91cfe370a089c7110dd1022e1f18ef0809b00d46da804d011636540f281131b7a016c114c37f0101044e69980350c4e13ec1ae851b0226359c3a481fd1a9636ac2e584010a8d07960268db5006607946de863b1afa080c3a441e58066013410387488227359c0e781131a6600cc3a4411383d207440f28dbd1a9605a46be408b806a01341b98e1e810708a40d4404d809a365402f8113184600bc1b98080809b33941d18c630226308c0178db5067a110c045804d1a96017473a80831b7a07f4313404d809a359c29485390df618942cc8727839e022229cc8571b55022e672841518c601346b38355011636f428d83470df6189429c8d4b03ba166229ccdab011636f4672841518c6359c2e580dd1152174c2d285390e89022e1aa8ce5082a0cf4631804d1ace36ac06e83430dea1bec1df8e630c4a14ac3938d4b0402017419e81c91e1608c40454727809a359c119852917bd0e8e0898c23005e016403f8ce51b6a26541d18d4b03fa08043ad43a386aa210c3938d33039e14a43a283a304121cc46de84fb0a8e171c6d549958226308c02c8f0090af10541ab83468d8708d43618d948e4f080c3a2411399ca36d40898c630e4e01645f047278e4e210e1b98d948e4f36d4672872710860cf420a844310ae0dfc6de8d6703e607a46be89951a65210e6b380e31b551c9e6da81cf06aa33946b38be31a9605046be8203041234cc6de802b043613ec28e86eb0d761ccc2a386918b9636aa089cce51b6a359c04680d510860d54089816d175a1a4478581cf0e4e352c5f1c1fd0e891c9e6b387270a5214746ca83791b791a460268d6700be01746ca8d4b082a14a41198691068d2eb65d68ce4908b141c338c1af05f606b2089c84306aa359c06a8ce51b6a0dcc6ca8443082a05044228d7d0276044c6548be30ce2352c02e81fd1e152f8e018802b1a66080c14a88978a2606ba421cd6701aa02f46728db50e7a2f8c672845d112e045c4214be38886017c5f0c08100622eb609d8ca89347144c0d649959c2e26463178dc2924f18dc6de48838c52370a3adc6271b791d2e31a8dbc8e8b05046be4741806601fa378c05901011b0e1db8dc08c4f18ec6be46238a3a078c0db44058a52015c11a8990836b090c29b8dea8323090c44140c5837a033c09840c385020422043c0c3010e06d400280c51876064461784050c4630fc313813b1df63092313c0c3032230bc3118c3f028230e2311c37d03691016617805506aa073c10081fd188230e461b851b0b963a343a241918186021c0da8191080a31241be8c3f0c4605a43138c388c47030c0438191036a0df461f84051bfd06460618087040207f46208637187103161b981b48187030c1bf81b4811701441a186f518e6398c0458e648187021c02e81b506aa00140c8833d00a21b0c0fe87411e0a03146988be30a4a035c04686bf0dea398c06182310a720efa062c6c3010e01740fe8f050e8200146588191036a1b0c043837d00a20d5428d86bf0dea398c02e81fd1e0a1d040628623011a1bc4061874b046214e2311cbe10c462f9a3a5cd350c4634b2361c1b506fa1b0a062c0c51a011bc602886cb046e3c22361c6c318ee34aa361c6351889153619e83be8997172c2d98d06832306d40c8844918dd0646043819103fa017401a807e832306d463b8c43032110be21786be855b103c19d42a785ee0bcc2c94191832234641c08d1683230ddc1bc8d2a818b18ec3118cfb0e82342a043c1b5018a1d6c062854d186e001426580e3175a1b0c6178c35036a0dcc61d8529010e0d5420a83470df6189431a8c41054e30e4378825903220a841568c490a5a35a43158c468de306e4150811508b60b94493818113450a9e0ec82a6899703140da875b018a30d400281b506e630ec61b83550b9a132c6f840c5836a0314378837d19e51bc60da8cb5000a0314675835506fe33d406e80510de103160da837f036a0d5465a8005087a1bec31286f51cc614a4028833d132a037411980c503221d2c08a8e8a932b06d465989948e971d2c0624cb5836a0dcc1bf8d190c6a31ba659c6351a05)))) (q (q (ReplayFast.packedGroup 6 0x34cc28d836109b60e442178daa89b701345d5827908123ae46544237839e01345d58079004e052411b8d32863b13ec1d142798a26010419d42778a7e1762029c1cf0b5a01345d580d9008a36f42a981fb03fe34cc6be8027063a189c33f86810d761b645f382791b86086c611804d175600ec72b8bde808716b46318d67000214dc0298dbd1b56136c0218d7d02d233940268bab01b20114005806b1b2a09dc0f384398e4e34ca13bc04d17560d6c61c80790cfa1a04711870b06860f642088415099236d41bd846c808701345d580d9008a0c74021804d175607c40008537039208c413b86db1ce6189c01080271875014e000853700a610e426dc5a5039110e60268bab0087019c02140539afa01345d581f50b5a036400085a500a5104e28d83610825014e0008537009a2eac02281c9001601ac6ca83610a36014c6998413804e13ec21c40538826014c61144138a3601345d5836100463902202c13f1b69011e09e8d7c808704f46724001880a36f46e080850a9a000469984fb0a2e136c0238ce5009a2eac39b8e730085059e0118045082500066e084051b7a16c42d98db502ce39cc39b854d0002308c6e084051b7a145c042804d1756151c27a84f91b5601046e18be1080e36541b783388b67059c33e8dcb1b8202140268bab0b66352c02480bb1acd16ce2028dbd1b8216cc0b38e730e6e15346e084051b7a145c042854709ea13e431d80411b8635f414b81f9035d16ce2d98daa82cf011c672804d1756010e2da8043009201140258d4b18c636540b38db502ee01345d58145029232a46be82b11bd116d62a6804d175600046118023010a216a023c54d009a2eac0008c230046021402385b510b701e406f8d668b6b216c699804d1756011c2a68001184637042028dbd0a2e02146d58be10b6a365427a84f91b8601044ca8d7d0c7636d41b78ea4932b216c69984051b7a00046118dab008201345d58dc1010a153402385b509f2370c27a867d1b960a5c0d781f91ace02ec6a5499180820ce242dc4051b7a3704042854d09f601345d580011846011c6d585b58046145c07085b3087310e403c454d880a36f4216c04d018a2eaa0b5c42d084e122a000c4051b7a01345d58001018b0d9c6d54001880a36f40b58d3309f6370428b8085018a0004739873709b503160268bab0086011c024804500de33946a58c630a9a36542028dbd010a37040bb86131ace174c2da885b11320d2c062400180021d6e042804d175601e42ddc5bb1acd0e9e06d8daa84eb01345d58137132905ae2a68d9502d632a46b38dc1080a36f46d585b3009a2eac07285d3113205141b78db4846f07e46be416b809a2eac01c854d1b2a064c11b8c6300ca024400f80ef19ca011c000808504ea01e4340870b01e215346ca84051b7a37042b08dab02d616cc1ea83911c8909d64c88daa846f00e40008d67009a2eac0228dc1080a36f428b80850b6a08dc06c80790d0239cc36c873704ea151c10b84f90cea0a746e14003847a188a000c54d1b2a01345d580010042000c01380251a6632a46d58991074e318c6e084051b7a36ac2d98517010a01345d58d670ba638dc42d88991a960dbc0fc875a876b05246be43a78a2602440328dfd01e20ebc1da85610b7e0e9a4c8c04d0d7a2eaa365c16301de0a54082454d80761b2c2a6484588123852421c40f132236d2365c091009a2eac0258dc1080a36f428b86cb004a32a470883911b56359c2d980e5085d1b2e6d5804d175637042028dbd0a2e021472086bd81ca359a003c517000d10160268bab1ace10142ddc0e51b5510160268bab0b7636541018dc10b7636546b380850d7a10146a546bd9b8216ec6ca8521009a2eac04286bd1a66009c72046bd808221122ddc04d175616ec023804919ca210c6a545bb8d7a1b2c6d58065009a2eac61a85bb0042009c0118d331846141c1b883391be61cbc20683a1011530d60268bab06ca147c6da45bb9ace37046d585bb010a01345d580790d021c2c01f8c3507a930ee699884583f6211261ac3910e8b141429e4561875e158205dc52301751b2e6b38dc1009a2eac63187451afa30ec6e58e23186a352c29881ff0d9636540358249039130fe385868098771d146be8c39009a2eac6b380d9008a021433e8079009a2eac1518d9510ae32a428f8db506ca36aa61cc04d1756008401380251a6632a4617c2050a0e0a540d74745809a2eac61780251952147c3a246cb85461b2a61ac5230e412f9e1428be6985f359c6e08085046e01345d580d9008a189c34086d90b723b02313c04d175601e46178d951b560d946da851f0d26189a617c04d17560d7c5d64c25828635f25f3c4ff03412f8e2908be18046038472045678712159a5efc14319512eb60a18db50a3e32a24cac17719c91af642b8ca8810b021435e8dbd009a2eac6b381db03e2079c6a58d7d1a6605a401e892781063392454c52f10cb0dd42ac4857809a2eac09b814519ca1a4c6da4843809a2eac0b486930eb735f43a2c1491b691cce1018d948e4f073c42246c3809a2eac09e81371afa0a5465446bd809a2eac0fa8d668a7b0dc419b44018a7a0722042c04d1756021469981e71acd0a8e0268bab04070d6c6d541e589920632042c04d175607946be80851a96076c6b341e5809a2eac0f88d66810b073c0268bab1ace) (q (ReplayFast.packedGroup 6 0x1ac20e3c537038d07fe0ea8d3a83f71aac38a41cd87c611020dbc5e70bd228ca0dac5330c1506be07c815e835315cc49041918e220fca0b3c3ff091503ae13d86e6817302e41cb40c381fe057205cc7050d4d0216351869c809b06f41224043813e02fc129817501d61a5c359403d86f23952000c1670186010c000804d17560ee41d8803d0042009c0128d331952141c2df8338807b00f40008043076e36540268bab1b560d6c05c8085032100f6000804302ce0edc6ca804d175636ac1ad80b9018600f4042867f0cfa1aec711843d0d7e352c26a81fb03fe359c6998d7d0746009c5f381a11846370c1418ca9006e395a0b3c0b9018600f40428043009a2eac1aa837106f636546da81670cfe19f435d8e23087a1afc1a18d4b09aa10540ca806303f607fc6728d671a6635f41d180270342308c14180910076372465441679b560d5405c8085009a2eac0b381918d7a01e20b3c0c306f636d40268bab18720ed205cc0010086013405c8baa8187010c000804d1756030c05cc04b0171030e0218001017201345d581910042009465480231846030c69985131b7a06a414a81670812210a0d4c0c31a66144c6de8d7d0c6206a2087c10f036106460268bab1b7a0d8428d8e870eb5031603181b4818701345d58dbd018636541b0851b004e02142dd8e408187010c1db8000807b010c00083b7009a2eac2dd8d95007a34cc00080430146352c29480c3009a2eac0138049010a38b2061c04300020edc1518d94807b010c000804d175600f41db8732807b0004021803d01730edc6ca403d807a0a440628dbd0a0e01040d7403d809a2eac01e8c25195100f60628dbd000202e402180a31a9600f461780c301de14a40268bab00920214021817709b237a420882a10d8d031600080430146352c294804d1756012404280c50d8633940c88685036e0a8411887248323000402180a31d0a352a062c04303220314654827519ca000402180a31a9614a40268bab0092021428981af068a397a0c8c04d03222eaa05cc04d1756010c0308ce5017236f40c8c1371952031620988828187000402180a31a9633940428e7b1af902e6021806119ca002c28386c3035d028e0318190808702e40218d4b009a2eac631804515ee2be401f80a30532030c6da851f1b7a08dc6998027039a031402683a71755073627d80270a3a011433f867d0d76372c37581a1039a188c0dc827b047208ec37386cd044908de0218d4b017200fc14c80c31b6a147c6de8409009a2eac631851304f208dc19c83911b2a0d546d5843d01b61bd438585c707a90a6605c80431a9601345d581d503be078c6998d7d185e36f2061c0b918c601345d582991b7a36ac06d8c3501850a660268bab18c60da41d380c38186028c61180b9007e01345d58c63008a01e409f8149004e33946be86cb1a6506a66e1829d081e059e0d8833b021f02bc08440c38e9619f471180a3184602e401f80431a9600042828dab186a10f46ca83710a7a0ce41d083b30b7d028e05c803f035236f40878e571b86028c3178db4814706a46de80b9007e043c72b8dc309f2010c6a5804d1756078c63180d3011a008c022840906720cd428983911a66028c33f80c4814701345d580230d121aec05181a102b2030a087c0431a9601345d581a91b7a078c631835502ce19f471182991b6a0dbc08742998e9606a6631804d1756034c01180b9007e010c6a5851f1b6a06a46ca852906be39040ea84388353141405c803f0a7a0e1c05c8505007e0dc419c840d0a7a025c1d540b9809a2eac6548c25195202e46de81a91acd080e28989908353010c6a5804d1756078c0128c63008a03643a886c91ce603160628078817301345d580250086352c6318045017234cc0ea88571b2a14a46b380d90b321b24739820300f1043e21e8d948173359c1028507000214ac0268bab004a010c6a58c63008a076c06c88571b2a14a4390855901071b241aa8e7300f1010e0268bab008636f405c8d7d02d2339404180431b7a02e46be816919ca01345d5851f080902e60268bab008636f40a48bac80a7144c02086708087014c0268bab000214dc0218ca90172011c61240b9809a2eac0218926808f019c1588edc808710b4029804d1756359c0fa8c6301b2000429b80450086019c0778edd056235f40238d33004e13ec03c867f0d762f9c0d08dc30502381a023c03d053606a41808592808710b4029804d1756318c6b380d9008a3394023810f0086008401388971a65010e0268bab18c601146b380d90086014c2168ce5008e043c0fa80790cfe1aec14c8d33007e0c743758c23042e01345d581f502c6042408280191b5602e42e58329132d0a66216804d1756318c0228d6701b2014c6728047021e00f444b410f9b8613e40268bab03ea0a04217867f0d760a640d0810e8533013414c8baa885f01345d580790533009c087c6c31a65011e672804d1756043c14c8046821f00fc0878e04882700f4288829d035d043e6728053009a2eac0008537001e005476e82bd021e102c202405380a636542168043009a2eac6318d6701b21a4431a8db506de226213bc03b066908de1b7843a80a701345d58d6703ea318c06c80531b6a1a442094053809a2eac1b0851b18c601146b380d91d0e08da021cc631ace010c13b8052882701345d580450826) (ReplayFast.packedGroup 6 0x107a372c3c901d915de23a86030d621b942bb4dc988ba05422bbc27b058a15da2c6c38d0b191b7636e828c9b870b141464dc18a1e17ea690cd2102bd06ce17781b3047d36f61c4848a855f0b141574db58bd6374a6d5c3cd18f936562548eac95af17ac56b40eb861e03aa44cc45511310a2607c8289035d35f601b81049ad30fb42f14d678032003c0594d4b803202ca69ac34b070534ce07e89109a63064c0ca820c9a4303fc69041a5834a02b41174d2d8b0a1932695c5530bb134a62ee860c99e7197448f4ca9895a16143874255895a1614654410384aa040c2164ab38d52056a3aec319097606f416d8cf30d6a1d7415d8ab3048d33ce2bd80bd00990ee62d283b885e333cc352421984320bc20b7c31502dd349e5f586f318f5349624f81ae82bf126407f815e8e970c443a548978082225a144c6a50dbe0a22118c031002a041208dc11b09720abc11881729a43377414647558eaa19e40d74baf893e2ebc33f40d397fa2ddc0698c509a3f154c1094d1796d2171c5b64d158016041a688c4bb063205ca2bdc3190af52ab622e8459155934362d28de68a0f141c281829e95d338645748aec8497033c2d2824a931309944c44cff9aa633ec1108bea8b4f169c2d484f299cb049408f801e8493033c363824900ce0912318cce5180e18c46104ce58c36185c60042498492091429b8edc985f12a46fd47518ea2339258ccc2f1632034c06d8bee95a311645684ce599ca2bb23a8c6530ea105be35686d502de08fc08881b383660ae267bc6b119e71a7c0a64cf1871a1642672c65d154131161c383c10b3a311261dc4b9089a30ea661c75d0ca131de17e8c769977040c1124cb78636063265ac2d500e60542658c05900fd32a63878a078076394a4d1c9a3140d31de179818c8c27184c0058e5298df15c460b4c63893203ec22c83fa82971a9434f814a989b0b540a74ae98cb22ba2624c10304452ebe3558bae97c3026c5f040638572018c15e4c4796b62d240f68b60988b0f042d08e8096a3038458d49a38cba268a35dc4b90d752a8e34a80ec810b02140a84a9f9e0a00bc5a841ff953e340c0ff8b6c953f31140f181ef19d51b3624c86cc940f2a8c54f485390a6262412c8a06954719645514c459696075c5ac4c4381f6374a620c09d02b907d60f881f503b634fa61ccc390d6130ee1ef86ba98731a7c0a74baf8eae06ea58ccb19175e03846264c3585aa3092617cb191606035c5b44c2580e62d92611c34b17cf130c1dd487b898621ea5efc49f0da603ec5ef40638a76018c0e44be380b201fc00680d097c319fc34a80e697bf07ec6e946e38dc61a825d6c05b02652eae2ff86508e93016c3a4800f02652d4600980b295f300c414f41bf824a06fa57bce5f0e9115de08a82ae88eb12ec23a45758b4a379226bc57709ae15d2575c0bd02dd2ace2ff85950ca121ee43d8440934719b4575499786960efa4cac4c70b4a033c6f3485b8976216a493c0cb124d264618a8174819303340644753817e0c543a941038da21a9a080c1010206007a493c0c7003d226608c814c910709b4133896690f712241dd4869848e21a4124427380c609ca434c0631db9216e05f817490af00ec19d485384da09744b848438bc213ca3adc0af03191cce2b987328ea712e40ba463b817e18ea3a8c66715451d2e08d84b902e51d0e24f83d48e67027c11245a38b3a1684279459f813e103a29cc59f0b4613ca021c3150085043e01b810e89b312fc348423d809e08f2003c359000d11ee28d8538834313fc0d0425f84ba097a217c4b9085d055e282847a80c3018426c40038092000a047c157011d1c9e25f8de68e4312fc61e46eb89461c3a363c4c70d8d0ab628782ac8db701044d145c586fe1712035c06b0e8519d60208674885b127421646d9893a170c21646d3892e1b3607d815e8d9706f415c431f84ce0c7a364c49907a916fe24e85be8d8f033c0bd46c39ab604fc66146bd82521cf235dce1d02e51a461e0848309a51a2625c811702e519fe24f81608ce323bc04e8a788c7704540b7462780c6391a311c2ff150516fe04e8160888b15a42ea43a5873e0e9424542ad807e0ab21e1c03d09860de428284450b8a12a41f183c28b7712a41c3808a8b6b117422d84551565068614381a08b67173c2d545b181fa03ec417422d81f2056a0d6c0390a1a08b40d6459990c6028443d4593880e17ea11ec23d0a462d422bdc4bb02e915e62b2888f0cba22c22b2c65b0cde2252200c06b08011536377831e8a7b194c42f452986b62f8a05dc2351dd602ea27ac82d10a6028442544db8b4a091a12fc25104be21a226ac4ed0b21121e273859088f70dec2ac443d811a0354052443b86aa393221cc37306e2083a217c11702e110b60508160884315ec2c084f2882b15942454127892606ba090c121024e007a209c57f0af213ca207c26500e603b2206c4e909be17ea202c49307ab026c0b043b9837a092a1dac16b07790ece5aa8d2f03c633da1d3c47b07e90e8e0de8246868b17a42f58aae8687196c3328abc81e70fac079431d82f21d0c15d4095871e0252151c4e91d1d0a6e2f083ee835714340d542998c8218fc55e428b8ea60a2a141c6d30cf2057212ac21504aa089213ac573093606ea11dc3df0896108211cc487075508de2858338837f06fc15c42318dca))) (q (q (ReplayFast.packedGroup 6 0x4400d80b083a72f9410e8bf683a3074c0e841f183ba2d4a0e8c20b03a2073c74841d185e6082c3b5832105ee0bcc0ca819303a20b3c0eccced16ca075469b41d1832a064c0e88ced03b207c45a441d1803a00440828195033207440f38b1d164d082e105876505ee0bcc27284f1064217dc14244ef893e1d52142c75f0ef634c43b582850cca1e12142c4ef09ca004400b81931d5202042a980f90b160a123c2c49f0fa61d563aa81ba850b322c653828518f1082e0ca819304161d920e9c2f705e6004400e8193003602c40e9881b020a2c945ac8b190f0a1ecc3da87b10cfe127c07c86ab0eae0c847374b59903606540c9820b8642082a592c01d002204140ca819304ca2c740398b2503a22c9a40dc011002e01fc11483211a6108a600880170451074e40d82f70022006c05882f3032a064c6a983210f722d645ec8be917d6074c3c287b30f6a0a145d74b598f7206540c98b191a7203845b28b4b03a62d626a9c3211d2213bc272858b0022005c73b8d3090370bcc27284f10642354c2fb862d1ac91f4e3e985e910351f1613382710f893aa6008801d030604123c7c16d0309149625085248f0f1e1c04f878e9d4b115c73d4ea38022006c71bc303016108e62528c3d0b0a08e26e4c0751b912ece3dd85e90f8d2c763dd80f90f0d1ede32e87b68f9319743e44b198f62026c3c242af84f60aba0dec1bd05752bee58c8e3715f62c7406f8bb29d3f027c04e88d09d3b004c00580b29d370bc46e84e998c7e125c33943a7893a03ec0ae86a70d4a1c1438883a7072d125624a83fa9d2f140c6f143f78bd60fda5d6cbad001e387a65dc4b51321101604d8cbb08093a561a58e2e99ef33dc0b94e71893203fc7384c3b822e30ea748c011002e01fa747c5630a6a13ca691c0e70d2a05822cbc4bd0b2d01461ac8d2300a138fe2048e3e8b3700d419a405d80ba0804763419f8a36067a017c02f0b353a360188e1e868b137c30541b7868a06dc51c415d81f60572345c2d105a625da21ec68b087939760078e5c9d17196c3378a8e9d130b5c15e4e878986111a70ec3190d11357e110821b1abd34e60028e1d1a712d860f381d103d22d82676cced19f6076c5a64e8581f6149a635c14318d53a062498de09cf71b3407d808499a3045c6684e778aa602026f0c4cd1bc2049a73ac0f9029936d624c8db49ce3057c0fd83f69cdf2ef45dd8bb7050a08740dd411b84f60b1c302811a9ccb12947494e21897a11025f6cd5719fa08845f644fd89fa3882731c4a50a4b12f426943498a4a0d22460c5bf0173027405c48bb8d4a1c441fa468b81fa03e4460443d92f203ec45d4045808a036c1b38078833f13ec2a3402b843600ac1ca819f0d1610f205dc21f017511ee27d81e908f5030623284d280a3014406045af933a194c4cd453b8a76182a05dc5af0175388610e8e209caf14ac29b820e8693015420d83489cab03ec17886cc9bef0e1c6fb417982f201ac15c4e5383a62d7a55fc9e70ae62afa242c48509a5345600a8d148afb06bc76786888acf15f42b34c418c021092293c49d1881068601681a0876b130c1da431d80ae149a034c0690639393621a8e2c9a732da40ea8d389c33141470c44b3896612d425889549c8f0c2c3444e4180d60efa4c8c0bf132138de58c80d901aa03745844e2f8986110257dc0e501c62bea716c06906a52176009800b016114f629e885c9a8b00ec19b4c5b98b6356a0f0c3a903c12c7e0f781d51a89257e4af8c5b01ca2c7a62dc95f18b5389626f83529377094c4ec41c984ba099c4dd41c7838e0724092873c9c3b07440f38b5e9a770cac27941f383e634ea70cc03b0671385e2868590982f087410d8c169c2b37cc1998e150a1e0a7a6a8c5091d1216426a7c0e3161534fe28283389a27069c01f829e99eb23f4547809d11290946436887504a222525adcb0516ca038c5bb41f588fe353a0f9c1f519ea07740f98b5a99eb07d45b081d916f5135627184d4988f15fc2c2833a8f73064c62347699be60a7a243c4870ed209443b3448784ce09743dc440389be121a068c035066d0036006800b01a1059e2018166988f065410548579afe366c1b08b8e83ef142c19941e18a16215a0efc1df03c233d40eb81ef188d07860ef81f703c2311a67acb4d03c633b20efc1df19ea074c0f58c4699eb34fc0ea8b7a83bf344c67a81df16a534ee6a88d371a7607dc5ac4d519aa22db40f08b649aa3078c0ef8d509c1b0d4c27483ee9c0f179c5d74a05813a231a131c2531409093e131824e92bf036406e8b8e849f257c703824f12c5257e4d9896d04ca21ba131c95f04c517d627484df0be9353e24183ba849f093c129885090c331ec5b5814318fd21366628b6b026e31fa131ce0d10c2098c426495f84ce0974136895e8d871b0c5b44c7b9a9e2d940a28c7a9c2300e41094e0d84a2095c4254e0784b2093c4334103814215c40814e0588aa045c67b86889a4317ac6904577862615da701c41b195d37fe08b8c389bd30b240a74ad79bd22b5c5264de98bd237a26fec50d036137ee2de8b929be32c2460981451781006600c801501a1210e421848a996732cc680411b8622046a061c49901852a8e04e8aa30b7d37b60eb8b9090b70c5c42d4d3381f234ca6f4c5e714892ba657482f91345379609486c69bbb0fa42454dd38e2e) (ReplayFast.packedGroup 6 0x44c193849908b21daa386c7170e191d9e17686e98302060c3c1464982fe1e2a05cc3250b7e127405c42ed85da1294374447d860a0612176c7870ece192417681b3064e11f43b7880b0f2a125c3bf476f8c7e1dbc3c9849f0ef11dbe25c8155064e0c942268e990edd11f631f84a70306134c2578811102e1fec24b8117061611f23b3c7870c920bb431f8155064e0c9425d8767022e06cc40584970d0e1a8436984d70f291d9e25d83190c920bb431f876708f91e1e32482ed0c7e12f42698481091a0d2c71781110f0e0c6425d847c8f0f04144088649097a134c253848d05da1e743c2c3270eff03ec1fa86d288fb0554193832508fa1adc0b942ed8c920bb440a84bd09a6041425184a7101e201c3cc877d0ef703ec24683270a4e0fd6352871108b20fd2176c6491d2612e424684a1101e11343a882ed0e311de60aa8327064a12e422a86730edf1c643a84767891a3a4a0b0c155064e0c9423e86b70d5605d406b81608ebf127c24d87908dd319247494683892e0642324c46508c611243af86830dd212e43a8871f0d6e391c32487550ecd1dae07d83f48ecf0be43fd475589721d4438f86b71c39192623184650ebe1a0c374844909721d4438f86b71c8e0bb4324880f0fce127c0c187928c93055419383251d3212643fb81830f310bb625c87510e3e1adc0aa864905da1a22374c449064e202c37488150bce125c1f946e98eaa1264374475f88ca118c22487190ebe11c43a8880b09321e540c187eb0cba205a3afc46508c61d7c25d84b9102d1d960c187948ebf1c642248155064e0c943a8880b032220543aa870d0d0e190440b475588920c9c1fa80fb0dd30c143ca4191864e0c9431f85e703221ba23a8c3270646045c20f473b83661f9a371c4c503990fee03982cf02a10fe61fc847307f51a363a8866f0ea2199432d8aa8855f06bc37182ae8c930c9419386728a5b019439741d9982e07620f3c52d056a34a2083c03506fe14142e285bb067100de01b8d4b020d076e0ed81e719f117ee63b8a348bef12fc0b245a78b4e03e407e88fe8b4f237407d8a328023004474745a3802234ea2cbc0111085040600881008b270044672458b8022169a29cc011188913ce00885a28193004406444218022249a209c0110a7104860088120873b0044209430780221082142c0111d050746008839c803f0044279401d803e004600e830303a20044142401d803a0c1a26bc4a71d250ece09d81451671075e1d981d71a9207545d041d783de075c5b140a589ae0294346873a89e30bfc2fd44eb8b861b32183c75f060d030625080c089cb128474944db8bae158c2ec4033842200cc106419f86c2067a25ac3e51bed10e628185010c9904ce007800b02650aae44b822e84d3263411cc653131d08b6643813716f107666af8bee83a712dc620415d893205720e3c0ff1b69064e0518192836712840e9405d870201720cac2e90365064e29b81c6821b0b2444c404387c6118474a401d85ea0742008c3030021006e25a8042802307440088017860a0632008c30509d63a8c00b801104d20be43f88789003a04345f7801b0b8e19245f9410d8fe209a45f785c117e9007604d83030f79006e5f8862b0c962fda008c2f906063a8c17f801b0326005c2728011003a13c43c487cf032a17ec08687e501fe17ac5e54195802e3a8c17f801b0fc20c0c0c984a509d613c40e982190ff2182c3ee87e90c020f2460d419388721e1a00dc4a509ca13c42c282390b26193200bc2d309b60c0c15583030036005a03fc09b0459005e3db82ff063606540088017032601fc17381d88a4b03e45de426985f20c0c13444db8cba19b4411448796ba075c5c34439813602743e041bd85b206f2155c4db090d0aa622d8aac850b162c3b74229895a34b210cc4bd08be134a082c45f0a4903d622c8e548163026c0ad401b80360bfc2fb401b80361d54333801b845217dc08281d1050a1fb400d844908b2115422e87e50fd21f74275819509e2064c21c860d0b2d006e0e887d9050a1fb43de8011003a006c10c80f50f3e05fc05887890eca041a07ac0f5058604540a6869b0d5a11d43fc421983a21f6414287ed0f7a0b0c0ca80110326006c3b387e50ed605fc058878902a6026c07d8e550d922edc5dc8af517760aac154867904311dae0e8876a8ecf07443b3876b85fa06123b3c1d1050a1fb43de8011003605fc05887890ecb026c3ec84eb0022005c278860d0ff2180c60f8bf908ca306c0408b128bef041411481d105c1041611482d90bee04140e88305060f1fd432987f8820b07443e787bd032a004400e8193003602c43c48105013603e45db8bbb043a09a41298307178e1f2c32582471796173c3148bc48bef08a416c87650f921d9c008801d003619bc32e881f0fae05fc058879b020a026c2fb476783a2121c2ba82688ecb07440c283050ebf199c3aac65d104d17de07c8bba8b1719743bf44db832a136a114c7b9045234c2142c65b0ff109a614287c50ece09a43bc42858ede1fc413587bc84170ff477641d388ca3a4a0e8c2f90642074417987c709ca13c42fb8bb305e61eec17b86650f863aa458e82d11919074617b82f303a2082c27284f1032617dc0e982850b1608743168bda8b1715a40c9862d19fd0a160c98221043e18b467d41d383a6088410f8d088417)) (q (ReplayFast.packedGroup 6 0x1234341c653158d123616385bf0d421ab40c0848d0d2a0bd4341448d8b7e1a9c368848d0dcb194c5094687817e216c34389a88d2b194c4aa468780e60964691463b8ca62b52192c32514de284c188863a8d0726d442d89ec8c93125c2f681ba8c23169468685d70a5a17da1f9c3f30dd5170e329891a8a1f08541298224895f060419144ab8d2a03a2246c253042a1cca22bc09d07920e9e22b83a688a701d4372441d8646060c1cd43f58cc6194c57243f3801a08da1cdc65315390e5e1848a1286d7196c573426384ce098a193cecf024d0c8e193832315c10c9e332832315cd0c9642d847513f90c8e32d865315bd0b1e45682c70cba2232163c8ad0ca60be445541618a1e0cca03fc16105f20b1c332807e858f01fc32d882882e312ac0e8864c82c3058403f411381420e6c353407f80fe044c3f7865d1041044e03f81130eee05c424f82f9103905c603f8325064e2084320811302a60b1c34386a1022601fc63b8170858f01fc163880d1042044c25784bb096e1eac40983e318ee1f540d780f90d4a1a7c1688dc9100211841a58135039a17fc08881290fb60c4c15742c780fe044c193849901f631dc3ea83f502bd0a66355815e839709ec1638d2082e306bc3ea415582ee0efa055c4c5024205ea053c0a701560072089c1130cb6044c0b881548323070400f417180fe0bdc32e87ee82cf1584223411382aa1e14332811282ab01fc0aa879682c319bc32d87fa82ab196c3ce411380fe208205cc0fd02cd01fe05c811300fe1fea089c07f02aa044c1938323102e200c0c087af0f0212e408b8453083e1c7438f87010d6e1e6c0b8875307920f4405e87cd1012209425f8d0c80ff01fc0aa80b902260c9c19181610fbe1fac3c584b702fe1e8418c811708a61e7c344416180fe1ba418c819100fe05840aa8113022e05cc3588ddf0ea2060c3d3419180fe05543b2416182aa12dc25d879502fa1ea203fc1530172044c193832302c212dc30081cb0fbe0644228849f083a1fdc38c86a301720c0c17f87710f7e01fc3e841cb82c2060422a86530eaa0be43d6416182aa02e43f5816103021ea20b0c15501721fac08987ff0c8212ec18c877508ba01d40b082f9102905860a9832706460c9424f867302c21bfc1b5419182aa02e408987df0fd61144320832706460c9425b86010395055614c819108be055417c88110ca6203a0aac1550e7612640c884490c9105561cb8191053211240c082f90f3a1e0c3cc84bb02aa1a0a1cbc183053302e414c87f70ca61fea14cc299032202e422f87710172044c3ef83c907a21f8c2e187f2853302e40c8845f0fce112414c87f70ede0c143c542998172044c3ef8327092e179c1f987130e021e6c3b84191832202e439087e3053202e4089845d0fbd0a6605c81130fbe0a641e48770853302e43b880b902261e1c3ef41918ebe12f40898327064a060c0c884d3020a12342528181072e054c14c87630f021dcc3be84bb0c821844369429987921e8c401829909760c640b043978ed61e320c8c75f064e0c940c881810ec21d8c3c08153093a12ec32086870d4206bc179876c83231d7c25e818107221d9c0c883970f121e721cbc39103220c9c19286410dfa054c04e83970e061c1c34386ab097619fc3d646fd8c82044c1938323064a1ba43c68155097601d434386fd06d6139422b87928f130c94460475f8e42202432982f9100d0fe61c4801e83231d7c3cc849d100d059e2f583f88173044c05c865d100502e605c87890cba1eba05cc0b902fe1ec40b386670321059e3c884d101720e1c25f865d0cce20a42c28166817302e43d94791897e1e2405c87210f4a05fc3c884d28f1302e43c487b38cba20223c4c4bf02da0c6c61e84490f6604140c283050cce1e223d9c7b10226170c32e866710511ec6336865d1049064608985c30321059e0b3864c8f2302e425084a30f6220143b787908f63044c25084a30ffa115c40247a78f2a114c3c6479f9c36107a2e1c4a30b0a32a4326803b1b9d02e605c84e50b851e1e1918d7f1c1e01d45c745c38cba170a3b5c3c90ec1170e40885c30f3a1dbc08984571005170e2538e930173112432e8787102e02e42e187ae817319743b5865d0226200c05c878085db0c2417640b9879202e23cdc32300ea0daa3c4c8150b861eb23c3c45f0cba1124408876f0cce1e743c2c30510511dee19a8333001638923bcc33303ee143c32645c389721d4470d8e4685db0b2c2e181ae8323203c22b87990ede203a089c2ed0322044c3bc8e650f5a05fc3cc47798226064417687791cca1eb23bcc113032213043bc87670ef91de626081130ece1304089819109a6128c25088070ef6203a3b3c4a509a5044e089844908ca1d9c32e87788eff17ac738477990221dbe193849901f622ec366476785da1d9c3d7876b82fe1e723b3c65d0225064633381138322060408982ed0ec50e6e382839a8e7707ec3664649864e1daa089c2ed0226064432481810f5919263b3818105da19243d384650942134c24f81530c7e0c9c19284af0d0e1a8419485bf0f49192624f878483231fec08987f705da1e843b787eb096e1cec3248153092e112c0c8476f85da1e84231834b0982134c240872902ee1102089c2f90ff60bb43d084c10c821294193832509a61cec231817f0fd61e2c25b81530932) (ReplayFast.packedGroup 6 0x1332259c4c90d1a0dac25982f70a9a132434682f3089e123c2be87950f2e0f2c740457d8caa0c640d4857d0f250dae332836a8f27196c3cb478d80e631323b6c119022e21023a6c2d110ed1a2e433842d106119ae32d866505f22b3a1e5c3cb0b3d006e335801b0df919ae00d85ac8cd30634248c3050d19006e24885750035124626484910315184632d866f13b116b617c866a89230bdc3a644538cb61e6220ec66f1281103e3c688fc861f19bc47e41e585aa1a2a0d4c65b1249006e00d81e505f205be332865b1435006e0f282f90922006a081c571035103b617c81e48037079417c865b0eda1dac32d81e5099203b420e85ad0036184418781030f2605bc0be89228207085408184050ae62bba187c9f702de27d200dc01b13ee19a44fa40ed83ca196c3ce876b0b3e1e642a683cb04a608543cf80ed02fa1e52076c09f0796056421686a70d2e1b44229840f01da088c22d83430c1a01b40cb830f05ba347a3cfc6bd02fa02f46e387948f3b196c3b5859f00361e623cdc115059233da3ccc66513ed1e5e3328a548f2b199449246a982a61aa41ea479382fa24923c1c2d11ce91df674f8839014221b22d6c25304c227d212fc25f0f050a8e151877c8173116405c419f83de067a0b7c5ad02dd0dce1b98e0e80b30164782430d86120c3443a47918222010a0bac3190696130c356875902ea05cc05e8111132e31cc2ca8bab088d15961e585648f1b10b44ec478b8cb628323c4c0a110cd1e1e32d88fc8f0b03ec51347838f06282413589b28f07098412989d48f0326ec506425f84e2097c13389b88efb393c0084777806a083a21fc52f087d1dd601a833a8ee7313c06d8b6a8cd719ac32d866515dd1dc62c38d2a8c1b196c33289b088871834221476f8aa2007a2d9c5630a5616ca3b6c665159d11e602c8eba861f196c3328a5514ee249450d8de1024e09ec187815308f21aa23b5c2f503c91246248848f0cb62b3a3b2c65315991d8e62880d517f91d861f483a48abb138c2ae475f98a2353406c8b768c1b0fa43064081806a020402d805f03991d561f486070bc51d4e1078e571bd51d465c78c1301be356a0f5c00503d62ddc0ea8d3c83d707ac729471d90c231ec0a4814716511c4e06781868e0f3a7478041f180e607fc5b081f116911c0e64b8b8f026e335a0f2c703060a0792381c4c90d190a2e14581ba8e0309ec07c8dc28dfb19bc32d866b154d1ba601a8382855713cc1a78164834b09c412e826d12e503ce09080f2815b02b40d282aa8dcb00d463a4691875a05aa054c691015200722d8c5b1106603e443e46d98a0a0cea36bc2d305920b4450e46b39cb228b42f38a268d2b0b244c046919c56007232fc3e90bc518464ad866912b9167e32d8665116d153632d866512b9137645386531149107620e88b70cd222d220ec6550cbe22ca1cbc6a302b90bb6073826385f2091a126c45b15a1091e07384dd094a167c18182470b0a0c1432684bf0e1e281c0ce4247883a061426e84bf01ce12942cf84d306060b1c123824d04c5091e26e859f01ce12fc25284d3058e0c0c20e82470c220bb4126c0cf0b4a1a4412642ed8a9a0b4c1cb82ed0db2197448d4691819e169470083be8c230bfc073454d8cba2b1a126ce410499091e25f84a509a6112418182471512274447a842d0d4e1a9434b871108a629f40608a9105fe02e451442ed93c2232c4e189b5093a0bb2166c2cd0d92348435182e90a99167e2cf86110cba2b92308c66d0b3d005600a83528b3f2a6432c8a9c8a7317c46e044dd831a107618280e6833b0e1c2f885388337196c54e407f8336067403f426384c61072257cae50c0629aa23ac9830c0626a220ec9b504ba27421fac0bd0d210e6e01d8e44872f0c341cb407f801201fa191cac70c062982123c247013e0274465424793c2026c483416f8cd22ba2073c2c7064605bc1cd80e7083a2b8c1fa824714210fd612e825309ba2a6a073c32301ce0e6c12383f4883b196457340e782de2b9c32e816f14220e6c19182c7153612bc4a980bf15ce216c35786b30d461a5c1fa84a3097e060c48c841d02ba039c569807501822ad220ec09701361c3c2c389ea87eb05bc20e8ae6873705bc1cd8a9b0cba2b9a1cdc16f158a0b1c1cd84af12a60fd448c849d0b3e284457382f513d60f5413286a1134e1ab43ae847514d9167e12984dd85ea27aa1cdc16f158a0c8c16384af12a60e6c5088ae707ea246404e849d05ea27ac05b83d50d421a9c35686970af611d422980bd14da2ad43ae89a700e6167c1e68ae30b4a2c0c2eb838109b1107632c8ae287eb060c191439b95ce216c35786b30d461a5c0c18919013a05742298ad303662ad2192c08903bd01fe03f84dc801301fc004416f8cce05ba123c687064905be191841d0736091c1fa816f0c221a1e2d287211c0217da308c3f5064605bc19282468b871b5c0974325897e18420b7c24706460fd40c082c70b86127c38086e90d2a1bf43728743013602fc10a82530d421ab4192868705b605ba380c3230b86060416382f50d2a1bf43a186a10d5a1b9405f885b04a62f8403a8ab68dfb194c4f646e98b0e17641bd87208c770ff46fb448d846e1baa123c68307ea0c8c2e1848d058e16fc3558757093e12fc2d285d70baa15a428081bb05ea16446e2824700d603042f3863a891b))))) (q (q (q (ReplayFast.packedGroup 6 0x1eca1aec35d10ae0da41af8d8086a30b4c34a40ef881203ba1a6c351069a11aa3dac6050f69114e2298df2911b05ac70648858cc624f2441c66d0cce256243ac1d1003d1d9643a8a8b0eca0be4565487d85a23812386c70d047521d632e8acc90e319744ad48618f4a03f4489414d829a11c40cd410b87c60fac085485390a6224443082f91165218632988b490b30bcc3d248538cba22d2426c66d0cb22a122a1c5410a86264a3e3c0f90f8e37420b9c4bb063230e40b948439086231c32e88d090870be4467865311a10a0e14189f30ca627d2141c6590cc627da112c28304490f061e68aa285470e1c25f874f05460f02420ca070dd520d642e8dd50e9d1ebe41a87af0292051c5914835967633340a28c6690671df404d890e8adf23242b7890c82072334081890a9053045c08c89328fd709643f5482782b20632412c5051047142c2ec48218bea39aa40fc3b70bad20761bf8e268f5301d475247a58f521e9451547a98f52294a00dc01b1a651cae00d872a9037006c56b45fb803617ea028c01b00a1206600d8852902f006c40c4815803621c2409c01b136d204600d8a14901f006c564480d80362472405c01b111d202600d889e87b7006c1ed43d980360f62403c01b14e1201600d8a729007006c496480180362a823ffc01b14fd1ff600d89c48ff7006c51f47f9803629123fbc01b14991fd600d8a4e8fe7006c4f747f18036278a3f7c01b12f51fb600d89708fd7006c4b347e9803626aa3f3c01b11ed1f9600d891e8fc7006c48447e18036238a3efc01b12211f7600d88348fb7006c4d647d9803621621e9c01b07a51f5e00d88ae8fab006c4ab47d380362ae23e8c01b15d91f3e00d8a168f9b006c4f847cb80362aea3d4c65305f229423d2c65d14a5110e22185a110f51e763ce88eb0ca623b23cec8ed05f21974474479388a60e0a207c40f121e23c432b890c8f0f113473d476b8cce1974492445388ca09e2227c453089d1bf606781848d6b0b440a6466f8d6a12ec6614661893a0274691465b866a09dc01a8b0884b7096c12b88908c23184445c809f117d184604d809d12c907ee1d7816a81ff07ec07f460d8036220a2d6cb651a9a03845f5459f81b6312a2b6c01b13a62624447454d8036197455d44c98ebe03740728b1a896312c44d085e912f112c62f385eb12f912b63008a54892718a46d9445b88b6194c32e898c88b726c4333898e88a7199c3318653154d113e22786590cba2a92227caa90cda2bba20ec4bf0915101632e8a54879f2afc2b7856d13bd0d0e30087a8864f006c32988b0861f006c57441d183a2390a12ac3871de106a642f8271135d049e1688dc880371e943c9801b09921bf400d85ac81db28144e6401b824e132400d80ed132a062a093c2f7003603b42648995030d03b607683030992049c34640ed824e19bc09384c90d1a0c14093861101da06a424983d50d421ab465d801b0cb60c3a0cec25503390c3e264868d095a08a412a819d098e10720d4c7870cc20c3a093c01b05ee049a0b7c85d1e01049e17c80ed050213240d4816f064e153409380f90d4e1b441a180e70ed613142298253042a026c3ce82230ad2066430685d50bb21e842a9845b021211bc63f4343824e1a9434f80f905f2113c25883fb079e18341a185530ee217642028452864f0c9c65d40ed81da167a3e4c2f903191f1e352869f07f512c622784b11d011eb62a887ac8f0b175428085d683bb32bc65681dd19711e0624a8784895318043028a5a892b03e407e88f281ff03fc2f58494871712a41c541c983921e023e2c49918851bf637e89a2862b0c2c18a41678986059a0ecc1d900090c5618c831514191f0e2c285d48f831df445147bf9072197441847bd8b4a308a3ddc3fd07491ee63568d108f6f35ac20d8d7a8d171a2c44447b58c0226123d9c35b1b111dce4af877318b51ec61338968834f069c57c4443888611023d7cc6b16811eb62c085d88483094c120478b81220072337c66f0f151eae04e809b13811e4e337879305f2196c517420d8bce2382019c20d006637f21b5c36b0d991ea63028884880b085412984048f4f1e840b2479d84a61e723d2c2ff09920bcc34644058ad210123d1c7a10652379c0b2852d0ba51e8625a832f09e51e7e563860514c91e7610a8404832b02f40ca43f99c120cbc1fc479980ee2d321aecb9110ae0d745c14797807e0cda3cac137193503be0778e3c876721341d98c65027e2ca2395ccf311ed12ce18c86011875053607c814d033612cc34d467b8c3e342a126c45504990e3e34d84731ba50e2e1d58331071600720e3c44d1ca902ae1c780aa8187030c0fd81c688970f7c225877e8cd7117c0e646658a5a0f0232acecf1321160e2c185d88afb179c0dd4175897605d22b2c1f71c261762266c0a1189210b20cdc19b035d0bc617881ae896711cc33d448f881e237c07e8904881f03e407d8a3c8797026c112436b86d61a8200dc01b1d16006c33542f181f20b44178401b8cde006a165c2cb1ce90dae38b823a833703e4178401b8ed6006c1b5830500361dac1b5848f0cb6066c258844f0796103c351872b0aca13321e5c01b05f20daa0cdc2f903350dae26484530d1a0dac22784b3096205f41e541a9835219543ca43cb891e15f41e587948afb123c32a81a9079710b4351872b0796) (q (ReplayFast.packedGroup 6 0xbe41e5426389d61abc13181050a473874073426389d61abc70e810504c513ae351842d083a194c18287d3030616ea1e5c6530fa50c7e0c185a68297113407d814b0d990c2e36380cf0b4a38b41df415b89d62a142c0830b083a13ac5428523063e056c181889d0136277218fc2ff1476148c3e584a505a61a9c35286a30da21b7c377889d063e0bac174828d0bca19342b4830313ba099c1e5452381f2148617f8a3a89d70c2c20e8ab708aa0bcc51d80f905a214844a281171d3613aa290c1810f9513ae17c8abc86171f2c185818315090c2e18584c58cce2af2185cab70f9605fc4a2830b05a6391c35686ed113a0c7e18f830313b912162408484895b20bc11288de892b1eac2cc4457844a241404d89de888b03cc5e140eb85f211f200dc01b01d61f820c6c30505f21be40c6441d883a240422282f911dd111632e8902883b194c48142af855e295c20e82f914b910763298a5e855f197452f4215820a2ac200bc215002e1f9210ac215100a005e3298016842b31dc00b82af0329057e0af8dd70c91071e0888129038e039a0a9c6530f9d005e10a8153002d0c4e0278dcb018d0a96306856c813f089404f87f0842b054c400865d0fa1054e15282f9100e1f541878c770fee1f5c0a985751021054e3e883130c7e09ec0be880d01f2054c17a87f282a7054c04d821515650f86401817d0fc10a9615282f90fa2201c63b85770fed0f1632885950bad0e9e16d86ca858b0b143e9435d9c663bb21a2c35d0f661a544478b8486831964331895c864b17ac48a430d8ca62452184c663118509f6271834484a30b4416a87ee839312b452541678ca6253a097c65f1ad204ba0aac4a3070e1072090c3010319027e04f880901421f7204fc09f01361f8a08ec21710661f02079c0f3028a04ec57f40f3976a04fc57e40c78a46157a055c65911f9015602185f700aa02ac063842101e604841f58e2f08be06040bf846302120bfc0b3825081ff2a343298a8e8157015426280ab078903ce06380f308410156021817f030205542fb83bf019e05dc43d846300aa03fc0e4816705fe0c0c08480b7023a2f042d380750cb50476112811c8393072412840ed844a03b404d88f084a3113c2dd84450bf5072617f8303021202dc0e48bc1039b1e0424a88da839308940e4867081ff03fc4438831111622240e683a706061e2207fc16705fe0c0c08485b1016e2f0432e87c080ab0efc0bb804310f6118c22480cf02fe06040aa85f700aa03fc0e6c1671126194c44a416788ae16ea07fc2ff0606059c418888b11121a2c07f887682cf0b4c18681670cba229c12884ea82cf197441c4055877e05dc021887b08c61124067817f030205542fb816d0822059c17f830300aa0f2408e81c9944a2a1c47882d10f51047632e8a4303922b0c4f282cd121d015605b81090b4e07345da8bc9177e015429083410dee1a6413e88ef14f6288c0e5877f07c2047213ec2d30cba2ac44818a0f03920c220e6c2250ce21974555416780860efc0bb887b08c606042dd83bf02ee07d426283bb0912059c02185f702aa06040bf8dc510f6118c0e686090c0e007c3c2827c839b15740e682fb0b22175422741cd82120b8436b83250b75055602184c508be05540e646418f4a03e4430408b8942022a313c8fd0ca623ea301c8370ca620e222bc6670cba2b7445b8acf08ae24922fdc5fb11f6224c5468457152917ee3298cf5152e381c47e45bb8b022a0c3298a848b03199c32e8abc8af30c0c227456b841e084c1598626899b09c412e865d143112ae429866d0cb22252221c54b0edd103e2eb844e87272204329887e864b0f2403a840f006a2caa13fc58f021216c471a8c8c84fb0f241e887648447073c19241278b6208942474043808601be0be849080870c9c63b806f04461af409480bd04fa09fc02185bb024e17ec3fd80750b7e02741e484aa824f3494352869f024e0b1632987ca824f03e4093427f80de31dc0ca82d100de194c111806f04fa03e463b81091bca063419386431036163c64682db19021f6c12c87ce84fb09f4037422380de09f4111806f04fe0abe69282ab8d4a1b7c2f4870084ff01bc329880484fb194c3f242418b020aac183423f8ca61f32111cc7700de065632987f480df15e4162832700de026c0ca406f80de06563e487f281d703ec3fc406f80de0c3c1938c77132a1f243fb881104a626540a980f902b61a8435386d50da2063417c863f0fa2204410a83170dce088c0758199100e1fa435e812905b60652037c06f0f92203a112c09d013e210a037cc7700de1f243fb406f864e31dc2bc85bf093a1a9434f86df00de1f24157408f8696110a037c327058a15e46f286bd031a02f417c806e80ff094c3f5406f8b7e1a8436a86a7093a027407c8817102218fc3e887f3062e094c10a8225048219846e386a9099a08fc2b5852300de0e4c13f827d011e01fa162c2f503190abe40387d10e020c4c16280f91036372430187d30f220aba2bcccb70fce0be440643278af20c9c3eb457985f215e214cc2990e2a02e231fc6410c7e1f4212bc8191016205412b87d8912f04241738c88912319644a04309861213aa0f1cba10b822e420eac1e31a82075468c41e383de078c677488f8f660d645cd4857800a2c7c6f68b5e8f670d7434a836306ae2e1a34ac36706ca) (ReplayFast.packedGroup 6 0x10441a386fb0c4a118426582e3041e090c062856b05620b64657813718e200fc0858e8685c7021c0518ceb03fe1a141508c7705c5132e5a58005186e036c1934461820e0df45a5836f19fa012c0438d030a3610441a386f50e16118400284cb061e174c1ec81e101c22f6209cc0871a0611a420386291a11041e0438d03020e2d2c1b38004820f021c681800506b233f473f81891a12185c685408782722d2c1c081070c3e00d422f86f1010d041e09c8b4b0702041c2364139827200122d6c70b00e60f6209cc13919fa0dec1ad450382c6345209cc693195e197c02f8693195e0dd433085030b5a33ec09c812d18e1198668481890c2a342a32fcb4b026e147c638465b8cb219b454746519746368c1ad8d908c9b21041b7874e8c932e441ca8b0c8b87397442e85c28c2718ec23543f38c260fca31fc4550f1918f60c1884287c306541f0463588c60d2c319456d81120f24584416782ce15b2311c4631cc5059e0b382f9129915b649d865d129d150e68783d2850b14cc14245418a8615044d2454784b6214a130c54104b624a2063c54704c22144063886e84c315b4130896c8a8f262c2b6885286ab280c4458259130d01e61aa80788a8b0d542a343db86aa0f6a1ecc35507b10d1e1aa834687a70d5435f436d86aa0f4a04bc36d012d0f261e4809688bb117404b43d187a2025a038c071012d0d961b2809688a3114404b436186c2025a1afc35f012d0d6e1ad809686b30d6404b435786ae025a19fc33f012d0da61b4809686cf0d9c04b436386c6025a2a0c545012d096e2a08096823b1df408e419d860a0672120c4c30481031e12c825a809f013c063461f8a0a2072166c2670599183632e8667159d16b610488a88b3f14143cb4497892e127c3ef44f189e2193203ac075012d08b61f6858a8283050411644c989921d7c2cf8b64895b037458b42af855e16b20a3c71d028e0abe1578b5a828f051c07280df1be1051e2568147082912b6597849581c62bf20a0c1410f5d047608e89e4882b353c3a843ff8a5e07ee0fd835282e3125425640d78a56129421c84cf08ca15542e7864d02e20ffc20a40d381a6035c5a88bb08bf72ca459780dd1629179632e886c8b770b4c3a6456d84da15b22d3c65d12d51666428865d10bd1606614813b186115b61378259141108b63d7822d027604fc59545218e06148409d8145167d148664b8c69027e2cba1e3c3c7012d050609c8141027a2cc2275c2d10f4913962528c76898f142c71444c58f9a194c17c87f288ef09943f9415382a62042237c043098e1e8a212c4550f0502ce01d80b2832b209c63b819505f21fda211c47307a9065663b8194883b094c5f04231846204b21fdc82506750f2e1a182c6878b3774183438396ea332409b8c8286a32fb41a88bdd043a30321a8c21b043e346a1a2c761060d06be0d780f901090aa6154846f0b1e042440d801b193d0c7e60380e31af50b1616288b70cba224a162c6530cce2252157c0e501be2ff2155c2d506a1035e06d80d716090a363b1826381ba038c5d8407780ee025a10ac383068a025a0e5c825067106de21284770845056e04b80890f3102e60cc87e8812f085404b8a85042a025c05c8a230ca6188a05cc15b0bca085404b87ff0172128444384c5083a072c224845f14fa17a407c84b70c021ad45418111022e24e432683030ad2272c04d80b10d4e1b4428781b68397025c10a87ff09ca02e20adc097042a194c54182ff144602e40ad81cb042a025c3ff845f094213041f1848b04320abc44384c5083a03e438086e10cf202c41e5421982521af41d786e28397085404b87ff017212847498097042a29f410a80970892194c54184c5083a0bfc51180f905a2131420e8215012e194c54182ff1446180425b8887109a0f2c54080b10d421a943ac86df0cee0a3431e82e90a7e0f120adc097042a194c54180b90ffe131420e89390976072c224845f14fa045c30086b502b5072e10a8097017224e41318a790e421ffa0dbc6c713fd02e604b81b707960bfc2628215012e107453d888709320f5435287110172288a0dbc215012e14820adc2ff1445043607c887c812f0be408684c5083a025c69280f902b602c4275415b821a131420e80971a4a226a04bc2f310f20bcc262841d021a28e433f809b137e16fc5188097058a1bac2c38663146d043617c815b0ca604341798a3a82b704341798a38821b0b140db84a104320434329815a836f131420e810d0d4a1c4432985e918c62ac2086c10d058a0a04352869f098a072c18f810905f22abc2c782d1036e116464682db13320fec44d41cb85f20b1435086ad03022af44a182c5094238742b6410d85560abc262841d0396043417c8aae821b0aac15782c50d4a1a7c262841d094203e408682f90adb086455a42ab898a107415582ae8a9b359c6be42c585f20b12262c4c5060a16ea290c653150513160c1821505ee1ffa10ac65d0cce2af410a831b82da03aa10ac65d098a19742a68945063622740bf841d0a42099c32e815b0a9a0b3410a431b8cba277418d83030b7506761818229094a12fc0ce455f90821c3c41a87268927157c31586150925157e2af8dbf0c3e36c22afc61d0c6a36da2aec55d0c2a18a4652455d9946187465544eb85ea276a131c263079719742dd83031395098e131865d0ffe))) (q (q (ReplayFast.packedGroup 6 0x103a0a5c653152d04ee16c8207053d04e6283855904020aea09ac2f309ca1a32092c4a718ed048609a82b51d29047e07c8194820f114403a814e81d31cac066c2f90fca194c40640cb8b1e006c084881b1919031e2c7801b0212327a061c5dd1b8102be32a83d4815b12fc2518d0d0b4a3a4c34380cd0bae0ffc0b240a988c61c82047c7e905ea11da043c23f0fe5021617b818680f31fbc13287fc806312f435683f50af500b6018807904ca2764329802c80f3021c0164031805a099c13682de805b00b4133826d0b4d00b6016803108fa2632018c02d04ca11f44eb402d80f20214047826500e600b40bf884305aa02b2016c08f04da0214031817f005a15d4018402d80c615d4016808f04de09b41818aa4805b0bec031857500f2190c047826f00c600b43d282cf038e1b1a047c0af011e0c0c134408f815e021403c8963011e22f407d809b0d921a9434f80a9131a116417f897703ca030c0a882470c4601d2054c0af0471023e0bf808480f301e4042c121054901e603180850aea01e2042c063018e02a42608085005a06cc065808f025219aa047c06305f6091c228857504de09b404787c70f49032e6f786c71bca04941a940c789820214132826d00c600b408389cf1bca030412581c3061502a6260808504ca09b405489cf13ae0bfc039817f137a079417380c1108603e40448b2b0de60aba054c08504de09b403183030aea2a92042c087015213040578987131a05fc45e830312c60bfc0f281a5018203e403a845d010a02c2057c0af0aea018a057c65d035102a604382a506061fa2043c64308b5018e031826d049e0c0c12e866712e9018e12780630606116a031c819005a05fc0e284c104b201cc0438a01013a16fc35386a50d2e1a7c054824700c604e405780e9017a05ec088863e815f206406083c880c7052c088806302f502a635e8129017a03a41e48463090a3a52043c819005a05fc0e280730152091c16a8087027202b622c8e7a810f021c22f821881532064016817f038a01cc26080a902f6018c056813880c71e1c1618062815b2064260824f018e10442c387a28153093c0638587005a0444092811f029604e4198838b0b260244054408f82fe00c645e826f11f100b605682e5055600c440c80c7005a02bc57b8be3011e091c307813b18aa03746bd40af805a00c440c80ad015e00b4018824f103202b40658cb100b21d040b1822f08c60d2c37485b300a900b601880c710320aac17280ad03ce00b4392808f048e183c09d8d7a82c70aac17282470c1e04ec18f408f897e118c04740af8e7a18d43a44031849202bc15582e5015a06140d98031060a0bf42c781631af10506180818480630aac1728031005904ee3da826d095100b60f3818b015a06cc01682ab055d00b60168141027607a2064c0c902aa08b42fb41e98e4200b209dc02d015a05041bd81e10bb204ec06341418eb60a9209dc0ad0d0e15e40834031815a0df406e813b00b200c4629413b81c600c45ff405b94b6194c52c402d855602b401684490062079c1578e7d028205dc0988e5f0db234d2018c0dd01c6016c1318cb100622ef409d8bcf02ee2bda02dc0591e0a016c2818580805b037407180ad005a0df4629805917fd00b607280ad03ce0abc5bc8e7d16560dec1b7827903c22dec5ba8b4d16fa00b40f4847b1bea13f20c5c257019e062a056c089015a01d415582e5055e2ddc1e883c90eca0b8e4128d4485bf195c4b540ad815a095c057c249031502b60568107018e0c041248184815b022415580ad05ca1cb415740ad815a1cfc12740ad8556022417d82df055e02bc2c380ad03ce0c740c284c100ea2ddc1718b74863b0edc76d85d285c70d5c1ac8b7916f60a161058d3e84e712b459f41e785ca0aac264407f80fe1fb41328812838b22f412c88d2834b25dc133830312c1058e258826d0d65052625f85f91cf238e209cc35504ba09b44b740c7834a031a085c6050c0229d2083c10704da09bc13289d4820f041c135827112c5041e3d8898a80f301e4138826d133d01e6549826f130d001e0038d010cf601e45a580071a02052467d814518e2042c681862f020d042e03c8b4b000e34040a48cfb027e32bc08581e71a11042e003862b1a0101e603c800706fe32ca083c1c51a1101e60038d0100f233f41ab8004810f12f46174079800a001c68083630786340a028c4851c41012e0b1854c800f021c68180050b8e0b8c5a58107000a021c6818007186e036c0288460800f041c23080871a060b8c00381ff039e028c09c82730a322d2c083800500960f4c2d686f4800f041c230807917b20a1467582e3169604e4083810b08ca00140438d030a36012c0f08d0509ee15140038731063a341a03cc28519d60b8c5a58139000a041c0438d0301c2008c1b78cfd0a36012c29480791a0e19f418ec0a304860314711856b05620d1c7018d0a850b0b8c5a58005020e021c681851d009210ec5ec80e1004601e43408e7306de1c2c39b8cfd07b61514294839509f20c746838d051a12342c2b182848877041c21d846186de33f221dc2e3010e2d2c0248d030a3a041c085846503c2341427b854508761cc2171c37d020d04e667d80870c6e340a085c10706fa2d2c0858cfb027a050c6578c7118ee38fa085c10706fa2d2c1b78cfd0096021c681851b0272) (ReplayFast.packedGroup 6 0x1ae46d38dcb000502ee1b38369067a0ba42138155108a0ccc26f823e814b0d9c1b48d9c811b0054038c3fd02a9005617b815500760ce427184df002a0fba020c37d0b3500d617381e5112e32141ac8c828057081c597402988ba3634232851f192a361c0148b8d00ea01c403b8137028633540d281691ab217346a182691ab200ac62c8177006a0f5c69f8263080e0ff46ca80010bc6304405d83f90a56365a01ace5d05d210ac0aa8e12805735646a18d87006a00ec0208c111a3a0234429802b047a00042e78d96806b35646a18233017a0f5c69f8263080e00040c68d990c8a0914439402984d2147c64a85051cfe00d42e28d591b321bc41c8835d04c6173462c8c1100020374046821f00521914052446588ca11742348d8d06b2367a234c2511cfe119423483590c5236b2234c25108ca39fc3148d9884a311941288b8d06ce361a232cd9308ca2e941ad8da488cb119422e8db3006a1b94134826288cb00d43788c611b4a00042e08d630bb2037442943ff88a6384a0a2c14507ae384c005872f07c60ffc207414588ca17140a2835f06ae2e620a2cb8d028a167c64a446588ca17145cf44659b1a0d6c6cf446386c20d64597446185820b9222fc29f04da09da22bc65d0cce2b72229c29f0495114629581ba888324d4329893687cf209419b41fb87ce11aa032c06503f510fe14385ee83b707fc0ed8b6116ad0206177808083eb07d4125443b8a560c9a212c18d089d104e4ea809b11f11046442893e881f0bbc0dd80c7087d10362848de287ff0bbc082830f0ac9037e22b85eb02e1032e06583ff1832037c5cb43ff81ca038c58840cb97ee35840708b70802f032c00b425784ae005a021c043002d097612e801680a3014400b40ad815a005a1fac623002d05260a4801687e718d400b40318062005a1f0c3f3002d0326064801687b7193400b40a98152005a1eac55f002d035e06b8016833b067400b43d38c66005a1e3c485002d0f0e71c80168117022c00b415582aa005a1cac841002d0e2e229801685470a8c00b43558ece005a1a3c793002d0d062468016864f17dc00b43258e9e005a060c0c1002d04160828016836706cc00b431f8e4e005a18ec4d9002d0c3e61e801686171c8400b42f78dd6005a177c4bd002d0ba622f801685bf119400b42a988c6005a152c4bf002d0a7e2508016851f130400b41818302005a146c4d3002d0a26268801684e7129c00b426f894a005a136c4a3002d09a6267801684cb14bc0dd42638f7608da128c35906c22e620c1c01703060b5c2d8424d9282194c49f424b9d26005a118c117167d08b626b801681d3092c07480b8844f060c00b41bb8a0a15520d5c11708aa33120ccc5510b0505f641280d0810b0e1c26183c480371cbc00583d6802f005c0428668802f19a400d817d002d054e1a0895b0ca6256209fc13f00da1b0c06f8bd0827f03840728bf1027e2f320a5c14501b3052c06c80db18f9052e61580e5184d047e1398b3881ff142c3ba40f982962a52074c3c70459033630680fe81970e7437c40c78a0a376205cc0b9018e0be445040c78ca6228a05cc8890cba228a058c0b10bca219a058c0b105f221aa04fc5e510ce027c43182ff10d602c6329886c813f0c9c31e832701f2060441e408f826e2f4a043c84b014220b203fc11508ba37a203cc21f160101be70d81b680af015c2a1404388c63a4a00dc07f0cd20c3c03c806f18ee05f4193801b013e02dc0218d2b064e047c23680750b6a2f0c1188b0a80370c3c037846f003501e633482f518ee1b6c334825102fa0334193816d07c2047c17c80b1000e023c69286a50dbe17a4147406f98ee19a40be80cd064e05b42b4806f00fe06ac17c82510162001c03c808f093e349414486a705de021c368809b044d02c60cc83e10ca602e43f9406f80de19a4262807f85ea19a2037c66918ee05b41f082d10cd205f40668569064e026c03786a70da2143c08f8c77042e0b6c03f80b10cd205f419380c705f2054a063c2db0e260a32058c2db064e1bcc17c8153190a1c4c06e8c2880ff026c10b8d2680df03a408f80b080370c3c065864300de03a424b8c77003604241268dd1064e1aac3ab858f1036031c1548c8103761d5417a85690bb217542a9854f082601fa126c24d01970c9c33482f90cd231dc0be810900361fdc2c7881b19020b4404782db01950936321868c818f206c234824d018d07765b081dc84bb119420484070ed105fe0be817f092106663e687db03321fd208fc11f01d1096610782910421095e251873884970f441e487648493397470f423f8f2a062a110c221160508e6300879e845b1d941e4885284330d9c7098dae840f2ccc1ac8b2c821b19744ae40f9822e12e422a810d01f20b4421286b505d21a7430a86dc83d32e741ad8d8a83cf19b444841c784fa38c20e2c32511c9070e2068e6a8217042c25741a98f6a11d20d2cd7b17020d6c6b841038206210c2b8856e832b245407c8163948e03ec472414f8212123c0fb859b0666137c0b1814f0aca19020a7c3c71bf6053c09b83610b7a062e6ce8d831c9a33620b1c59b04ee07dc709848f02c601d42d84187983a36bc1ca8d9a82c719245d0414f828a0da41b28e13193104d61e482c4824b04d425184a11c260bcc09a84d1024a139423f8481030a04a435e8441076e)) (q (ReplayFast.packedGroup 6 0x16c4636404985c20b9c15081cf03f23304024851d01050916671836705be333c0a18c6d053a119c0848bd7044e03842dd423f999e18dc671423d83c20b7c39642378bb206e617f844e8107020c0dc42338806135430542259c16010a10fc92f1a22295210cc3190cde3872105c49f0936243a103c789106103ce1498108811f03cc222808f1615074627681d083ab25243298946832b07540ca42058bae20946ea800b02aa0cda100cd3f03db19440f6836106b22e5a0f6cb8b06ce36120e1c1c305fe20820a4ce45029107ae15287a6821b199c08641e982b607d20f1c61109e9071e57d82c4834b071c0d1c201057106562438b4e83070d6c0ea4163911a05520a7c3df01f6057424c88ba826f02241d18bac82570e1c1528665064d048e6de801e820320a4535811512a103be179810881a7058c14080fd0329029e22a81831c6a327a03bc27f07260b3c29e403f8bb2136c41283a50b2100d609b80351ad60d9c6b6403586c20d6c6ba402b80e2080c362803502e210d42158077005609cc1828227007e034c16283c904aa033201fc02b044e0c1422d402b80ee1b140b8843500e200d40958123007e00ac09480a7030a0bcc21e40a7886a04ac091803f005604a410180d3014e04a41e8818505e619040a785d904da0e7c21840a78b620bcc0c240778d8a05c421a8071006a04ac091803f005601dc0d2403f908a03bc71f803f0202029c0d141a580e201d442a80fb105a089c2cc40d39722001442b81ed056204da015c02b01a632441ad8c98834708dc12b418f854a0eea069c02b08c60d9c647403580e2069401a8133034500d60d286c500e210d40c7830501de0be4182818505ca0aac0bb80d305fe16c401a418f80e21b14144818f034a078c72f834083c706040bb82c505ca0aac069418f84060cd419987790016397c26f8edd03020b940c741d7873e07da0d2c07108be09dc1d0843102e1068e1a0833482e301c4235416980d204c207bc06b00d20ae2043c601112901c616f808900e209a40c0808701ee05c4174807503460cc401d8e5d01d2062c0b48b3e834701c4134822703460ff414f848b041639e20d1c2df0112021c07b8075080e0686065862903172e445b680e3161905c616f85d9104a175c3968afb02b61e8419b415b8b4a003207bc07105f20b7c2ad8edb0a0a392c273852b0baa03dc19882f50b2103de19383d6810f01c40c0826905d2101c17c80e705be0224224808701ee056c2ad85051c9638c429585d502e2397413183d682e32d1430a8b4682b7112403882e905f2039c0c0808701ee0b7c044815b02e22d0c2eb854682e301c40c082e902e1056e224807105d20be40738181010e03dc13483fd05be022414f815b02e33974043826907fa0b7c04481710a8e214c5c881e3074a03a20b8c5d904c60f9a0adcb3f1686122c1ac83ad167903de11382f9022e0bcc41d883f1056211c16a849f035d021e03882f905be01dc29e407180e20b7c04382e705fe0bec17e80b702b60b1406682250ad9021e16f808904ba07946f980f705d210242038087031a05c416f8089031d021e04481e51be61cb4043818f02e301ac09b815b80ee116a09bcb7716ea0d645bd408781120c0c1828087044601dc0ad806b00562dfc582828702e1021e09b884f105a02e40438524826f01d43088b0481ef0ba412382df0112156c28285591c62139c2958531026e0f5c01d818b04ba079407b82af05760d0a0c7c0cd08b60b141e481ea83170b9c17f82fb0b2217520b4c541022e0982045c05f011504de19782df0ab23b6c21d41358f42175a07bc5051db638c40d2405d80ba14c409c40bb84de10e2045c03d1baa175a004c37b0bb1000e05d80031c2634fc01d82f68007002403a800300120d6c1af8d9d05d2101c05d851f1936063413480f7026e336417b83d71cba06041624003800602ec0048d8306ca07a428f8c930a0a09a407b8d571b06303407085cd10a617542958559026a08140454135845e0d4405840f780760a141eb40099726002400180bb17120d5c0f480f7007634fc1fe82691dd903de17b8009800602ec5c48b9306ae07a428f8b351be60f5c7098b55004200ec20382e9161e0bb45d4833f09fe0a1c0c6800901c62dba004c0b90012180c04cc227058900260c780f70142026400486c1034502ee00180bb17122e4c1ac8ba0817702ec1b3835b1b1d02ee6d083611b0502364248653108d022e0a18d6e8027002c00983051c6d013e09a80cc8007000c1858015870e0a94136863b02d60052001c2a5011a000c02780bb0116384c6d0836504320a240b540bb8ef6006c14f8da109160d941fe8dae809f37cc0468003075e0eb405d806b0ef6006c6d081d706ca36bc20388451a5e317c6dc8d491b7632840278dcd034102ee241808d00060d3c1258e4d05d221147098ca1026e337a046c003174214140468333066e0a7c005872f05de0ba4146408d8a0a0bdc0aa803b06720ff41854003800602345ce83631725023604682e90866000405d81610c2e2ea205dc08d014b109c0aa408d8a7e02340358b631be621143bd8b5503ae2cd414f840707fa0a942b08ba909162c840d083ad0d720c4c5d3400386ce01dc05280bb00d602346f988450ef60a7c20383fd193604dc1b38369067a351c0028da9031615840d0853518ba) (ReplayFast.packedGroup 6 0x11ac14f83fd048e0614182848b013e045c001850b074a1622001c00304923362078c0ed04d211ac123818501d20c141988263013e000c08b824919be0d6466940ed88d6101c2b48424804b00940f38870813f220c2084081813e02e40408206813f020407640978cb219b467a401380263c02030c76501e21e92002c00502fa001419e8021854a001e23c85f8800b0cf40cb800504da0a940b283870b9e0eac3d08e18800b065c709800707fa0012003c3ff032d00160cb8e13053e0bb4152848b070a065c70985051a8a05c4203844907ae008400783f11be6167c29f838d0886176c04f80cb00ea2bec1d880610baa025c678864305f20bfc00283c9000e063c24a8b28800f001c0718b00831f0a1c512865d148500165b480051612063c597409780ea085c18180370792025c0028b3f165e2bc457986ff050e17bc20c84170c8e19ca04fc1970a0a35146f9809f02260c0c17a82c4822715a405c8385016233c417c83050f7e10b424e8112813f01e4117809e832f0cf410a817108d60ff4203829f02aa0a94245838d032b37cc10782130bae20941f38e3b0b4a002c3a982b31c85063e10d843e80f3000c0ec835b00f20874110407980f2001a0c1ce35166d058e15582e50069052e42982c707961db42db8ce6820330845ea841b181501661bf808880a7142c0084049811e061201cc1cf061601c4080838700920c9c029846b00b2155c263820310ae06540c1835916a62d8401c40598616073c038805308d60124192810104da1c3c02c808f1c32080c01581df02aa10a4230405380920c94185826d039e058c029870f011e0dec11b82e680a7073c02981010616073c02483270aae0df40aa832b054a1a3c1368043064a0e1c1c88d3903fe06542e6836d0e12388c0a585a109e6165c1f681db00c20d240ee414b820207fc0a58d3882c70c9c19281cf00e204040b18557098e07ca0b1c10104da073c387805906f607ca024c30b039e01c41a6838704da01241b7816280930c2c0aa836f0091052e2e681f110a50406152826d051a073c0808401070e09b41b7816b033d046e047844e82030c94051832681df03bc2028a2c81df292c08b816d08aa02cc52a81c9043e0c6410c86b10d7616546ef83dd0baa175c0db8501067a05540c740b381661e92018c227148e00c45258181125e12cc52a40af98fe325c07180dd1786023c616403191ca034c0848a4705de060443f892f015e0c3c52085270d421ab401889f910b62952018ca550b4a00c2057c181125e21fc24c8449055201d405789f914aa12ec18c879b143e1d744be8089196a2cbc594869d01c60e5a057ca55030224bc43f84bb015e0bd44e340b38cb22952048c101035d023e048822701660ea411382f50729012e1548050806f00dc0d88764808f345c2e685c9172100de06681ef03d2012c2eb85d901de073c05c807302362bec0c081ad03aa00dc16a81f1011e132429b8117008e047a08dc5d7039e028c0f883b7068d03be077899b159e033402585d90bae07a40a3821305ba0b6c5208a63030215dc0ea40ef819a012c2ec85d703d207bc329899d01de051c10982dd05b6290c0628a650302075405c811b006e0bb20a3c50d05ea3922077c569041e08440cb82c305ba0b6c5218a65044e17a413d820b0515012e0668181009602e2047c6831589012e0f7855303d2033402580bd041a03bc04780e703aa045c21786b10d3e18fc2d7413f8642051a047c2a900860f1c0a38483011e04843de8724811f0ecc29080e3011d03be0668227027e0414077413f819a083411381ef029606cc07380cd044e07a468a81d508aa394408b813f1681052e0f780cd05be03ba025c0cd03de07a457d82f302960b7c113804b091e036606c85fa829703340f781e9006e039c22a8772806f2bec11382a9020a00dc0a5823f0bf507a60f781e904860e041bc83d284870334122824304aa0bcc2c74255836607ba122c0cd03de17fc11381b3019a07a40c085d70b2a07542ec856903de0914567821907e6039a122c653121e2b0c10586d31bae15f2121c0cd03de124c16f822701de03340f7849305be089c2ae823f85e6123a0f4c1ef036607bc0668243196208fc1c081e8847f0334121823f196107a61bc818103d1090e0f780ff1a5508fe2eb818102b507be0f781050ac907be0f780cd0486175c1228df3041e084c11f82db0189091612186e50bb1090e2e280cd030207bc282801b047e0f9c0ad85d5031f063c17a8cf0847f02e41718afa803701ac6f983e700361dda106c22703f70bd405b41ef854a15940e2c29f00e20a320d8c6590cc62b3a0d7c60f02162d1a0a5c14b0ee5030e0c682ff0185067e035832504860c9a08ec26f0ef104663318659116d043e0e285e9041903c624e81ae81cb03c471e4083830204c2040c65d023901b61f483e508d501261f581fa808b0ba4040403985de07fc6178202804f045c08c8440804b079c49e402386ce008c0128cbd03de01240418c3301b6011461f83d8804b01b401c862919d1008e1b382df0a7e008c013802517ae32f463685130716043c14a823e80931cd4385836700920f62041c1ef09f6067c2a28cd50a2e0edc673404981ca331a01ccb4706ce0b7c29f8511048a0a5c2c7804900720c0c0d84049968e0d9c16f8bd70046038402482270212)))) (q (q (ReplayFast.packedGroup 6 0xf82004c0eb024a0024094c5d701de1752004c0eb024a01c42ce882506661644004412584960a7c09280f70bb2209419983710676056c3944125863a175c0fa800d0e8903c6078803901d6116a078c0eb01e2175c2ec80f78a163922078c2a502ae1d1a077c2a509aa140400f88650d1d03b617f82f905cd0336044837d06e62f8c1e9407b87de122a037c06f10a500ee01d878a803b01f403d801c808b0f8c174807508ba096c022840f1735030e25c811708aa03b472a861b06d502be11c8322813f1dac313407984f203fc117406d880e0582018c0310915015e193815508a200c603684f2802737fc217400380ae0dcc227800300ae11e4152826f0bf21de2001c44f04de092c02b844f04de000c0748303070e004c1d5830500620612001c105048e015c227826f00f2027c2038189031a000c181803187fa00c204fc09f06e6119204fc61d0c2a101c6d14079802e396c06381bb04ca11442988d3d1aee1edc6bd8d4d046a332c30085b9026e286202bc45d095601d4227801700ae2ddc5c7807905fe041403882e1048e027c5c88451018e06ec2988b9507462e645af8b69046a13343008a0c813f18a42038b9680f312ac03a845d00ae2e3c227826f08d615e403c8b910c3a0c145cc8185085200c4061407988a2031c5ca8b9916d2193c2dc806f93ea099c5534057895601d422780e906060e1c0aa805706160ff4235405784de0bbc14683b502d610a45f3845104a218741828a07031500c6285828f09160e942c64017802e18e4316862100620b5416482d100f20be4113810505e6288447381091102163c4bf8a4905ea03ec4e480af190232ac1298437074e27ea018c01700de0414329805705e60be41688030810b0bcc440406f80de015e03c8017802e0214227805705fe13aa02bc0850cb2015a042c01700df0b4442c86630cb20be41798a5480bb2b6c489894b0632387408b82f50d5e1aec4f386a30845016e55288f917be2a4a00bc6370c5a18e400b805b0c420b0c307808500ba0b5416982d10ca6116c54d8a2d013e033449f806f096600140d98a94819b224c54d828f02fe23ec06680c1152a03b639d87c4819b001403a80f7170e362473f8d90813f224c54d8e670aa6001403a806f037e03dc5c5812d027501be49f811700de3872042c0170c6e18b431c805b0c42060416a82d1044e0bcc17a8085013e194c077892e813f039c52a893111ce22044bf89c9022e1d0c2a986a1000a1c5c0db408585ea09f42eb85d9036a39242f0815480b70be413782c300b60b4c1688085019a092c16f809f0bba06d42eb409f860a0bfc08481cd19450216137824b000a183c181846b05fe28944de8407060a063446d8179014208f4607405b8b0a08a4014c5dd036a399c2e840178c6e188431c802905f218b402d801700b9016e17f86d6805318e431686210c6e00a402d82d505a2027c32982f3072602142c7897f0aa636fa04fc2f30061016e014862d0c420b0c16a82d305920b4402d805d08b6194c5168a9b152a06f425b8a0b062e03b40bf82bd11f6044404f40ed987624fa042c00508d601d46d98d8d007a2e7a014c0ed0c72188431b82c303020b5411380f105ea0af42e1802905be021419481e3183d00a60028069005103c616480e7030218e431686210c6e020c220811719ba338c67482df081600146368cd5028600f45a340ed85920b4c16a86390c4218dc161845b00b6021415d800500d600a2042c55305be36ca00bc2d105a60b0c00b82ff04520c140f28a2911b60af425b82bb0222070404f8a270be621d42ce8566802f0214066814508d605c42a581d1080e005a066c55305fe0792042cdb31b7e101c235837d174a050c1568ca480f3017432982c905a601e436b82ff14b101e602e865905a201e40dc87a480f3017432982d105a60b0c0828079144e28b4042830511b60af4366811102521a843dc892a810b04143038609073a030a03cc10505de0b5431c862d0c6e0b0c04282ff08b601e407682a900860c3c1128db104e6033435e840d0736061a076c2c30c5a0b5404282ff08b601e4076408585aa021417f845a810b18e43108637010a0aa42a98db2810b041431c86210c6e0494078854b0109017616882c905a60b5431c862d0c6e0b0c52d8a2f131e015c0dc82ff00ba041403c80ed055204e46d840ed820a0bbc092828d086604e407681ec827310342ec40ed834e072a03cc10505de154c74b8125051a10cc21b81a31a26080202ec2c30c6e188416982c914b60b4451782d5131e015c31c81b905fe0414177862d01da03c42a98125051a04f402e8e130406386401482fb13b20d1403c405d80ba04e474682be810b384c70c80850e1d04f61618693057903c66d982890552119434885d681db152c2fa8dbe80af0b4c1648a5b05a228bc16a898f153a015c0dc82ff155203b4162405785a60b241688a2f05aa18e431686210c6e06e454e8a5b131e0b0c07886cb141a015c09e8117128205fc47e873d017a225417f82fb155210744ec4057953a263c0db80050aa6338c67085dd0c3214ec28a8057197d03c644a80f105fe2aa2078ca9d022203b40db800503662a5c11d84b9128205fc5ef88fc81db1c6438f86a30d6e03b447e817f12821a242178315017a0ee2076c74305f6276204fc70d0f89000e07680f104d2) (q (ReplayFast.packedGroup 6 0xe401d8005058a00dc03a83c901a22e0a01dc105015900e6411803180ca02bc02c8057007200c40648105000a019401b82c500ea0f245c1403980620324082800500ca02bc01c830301ae01ec05b85d5019e00ec0888086806300c40648065015e013c06b83be809f0324082800500ca00e40f582c5013e013c3838037013a3022018c05900ca02bc02b803080f7035c3e14031854a00e40c2817700b202bc144803b0baa0ec4018403b819204140028065007200ec04f82c5006e013c04e807518121c1c5c1403b854a00e40648105000a00ec02c8065015e0a240048303073a02dc1f2807b091603341048113019f01d45c18b6701c62c1a066c0c9020a183c0028065015e069400b84090705032600380ad033a1592032c2a5015e0a2401c8185019200ec349806502f5032615280af007206142eb8535076e39340bd40af854a0d54146829f015d021e1528355089200e417482ff000a091c06687bf0b7605340648086819b21dc32e88808193066c1658471071d02ee20a8b6a80730c1401c80af800e02b622b80f8800f0a94003803b07e2384c69f8e1904da002c0568353070e0f1438740ad854a001c1f88e1300b2015c1874007815a0fc4152859b06e6001a056c5d7054a0fc405785d90aca02b418740af87e2075c2ec40ad854a11ac1448203001207dc72b83c4814f11340a740a380120c2204cc0230e3501ee27481d080ef34ac00440718ee20022031c2a91d29017e14f8df880b31544004403b8a96002201cc305007608b4174800505da00e4113817f00b2017c124804f1705017e0278cd101b1016601d822d05d20bb401c822702fe0164726804f01b239b411840598012152c29a85d6807b14b440f403b854a08b417487a10256175a01cc30500ea026201ac2810212163c01a80d300722434087803b124100e614c803880770f3464e4039806a2b6414080d3158204246d5826b05ea27a201ac035007200ec17a83ce807717a42774039806a198c48940358bda03f4140858f021200d465382f509c100d601a82f5020500d60af80370ae60bd414140238aa6002200fc3f705fe1e9200dc15d0d4e1c141cc40198036007c1958327070e0a941de826d003200d4276859d0d1e0bdc278811a80330e1c15283bd0046006c19385a90e4614dc29985a109d209b400c844f09560c0c12f82c116e6011c08540198302006403d40358036007c011832b065a0c9c1c382a5077a09b42d185f102aa03242d5819d006a0ea40d082c5044e039417985b1030500d62ec80238036033400fc46b0615006e0aa801b0616002c21482a90682386475382510c2a080200dc3eb07d2006c154826d070e0c9c15283bd00760eac73083410482162c00681810005006e1938387054a0ef413682150a56141401d801f0d1e0eaa000c2ed00020be401340018262183c6638cdb00360b1c0008035168e00e422a8cdd06f6338c2e5802280730a9422e861319b900d63078131198e006c00082a5006a379c192853500be0d4c1bb830e806b183c0988cc7003600040aa826d058e023c7308e3308aa3372000c1310c1e331c66d800119c6172c42985d70b42169426d8825003e00b40d983e5040a1192016c0090eea0fec13c800b0ea5006e66d80e301ba00d2000c60f0262336c000801b01d200b4031807d007a331c11380e302922f5a00dc553000a006c66a402d90a604c430785cd198d0006307813119b600240168853029617042ab8000805b0164004860f026200b4031810b03520f3401c80ae80c72d1c06d80e1006b30cc0478bd6805b183c66d8b3f00e606a2015c36f0bf1002600480ad001200ac17a8575028100ae00485a50bae00ac00485a5005a0efc1ba852f0ab202ec094402d80560024067803508fa018c01682c480c700d400480cf030a0bf4173402d830a00b417e81e4805b00b42fe8c2508b500d617c80090b4a1754015807101dd00ae01582a506aa00242d281c5061e0a340fa831d090609cc38d80cf0dfa012417a85d51aa214042ac886918460de417980e7021204fc053807680570a941aa802b0e8e0bd4038402b80121694067831c801303ac004828f00560d5422d82c500e6018c1e3803516d630d422e845505ca0484123403580120a3c015830f0b8a0024147802b061e071407f85d8805700ac1be810d014603ac07885d70bb2093c01a803903e607fc076850d1c91043605185d703260022078c0a300560aa400480eb06060b1422d806300e6176408680f116da30d430e822b16e60acc0f8410d86fa00aa078c01705ca183c5bd861d1701028e1bd802a806b005c075800902fe116c2cc830305fe0b9c157819d016d00ae004828f038a03ac0158e130072070c114845a8057002414781c5040605c4044801701d600ac0788163006a0b9c05182b305fe116c01c804f10ad028e004808901d6058c35e8017006a0a3c22384610912028c5f340f18056002414781c5040605c407584010866109c230822308b609bc3bc83a50bb103ae0c08008819b0dec1854009819a050400440d9821a0932066c2f5001303ac00480718b4213a42eb85d50a92100c120812a801303ac06680f100120c2c01c8071024a1674412853d061601c401c82a5070e09b4113801f02aa17c407282f3096210f4065808f01b104961858227054a379c0b285d706ea) (ReplayFast.packedGroup 6 0x56405b803f00f206cc21686a10d561ab43ab807f005a194c13a85e7008100b6025802d0a4501fe0278c6e805b012c0ba86a1013a06cc016406181060182036c07508ba021c5c7806d172e18543148b9900fe2e42059c2f901610176061815902da1964300805c816305643c740af82b205b417a81848133026418540a785be0c2a052c095011a0c9a050c38704da0aa4263816b00ea0062028c3870769011e1a5805107e605dc750402f844e06040248325005e0c7c03a808d008d026617b83fd013101f603c8035801e01f2010c3730041001605d80048003000401a8004813b3a14002401f8002007a037c00100dd01160028001008901860008060813700040594099854a0e9202dc00100b50176000805d0009000e0008002804b000401240918002024204ac00104c9024e0008413000902360008450811700040a94087800203a2042c1070009020e00084ea81030f44002407580ea001203fc001018d01f61e0800480f70004151407980020a0a03bc001089d01ce3b9800480e30b34002406b854a12d2034c0011bb5019e399800480cb026c002405f817e001202cc0d50009015e04e8004809f0f34002404b80022bba020c00115b500fe00084e0807b01cc002403981b60012019c0e1000900c60008a92805b000456c402b80021e92014c00113e9009e00088f88047000446b401d80022482008c0011245003e1358004801b09c4002400980021d92003c0011549001600084ab0002214c17c8118800300e415280050002001c1398043051a1c8c00482a5000e00040bf82730086001472e80c107f50026152802b0001001e152800d000e001408880010182005c04f80f50159001e0008077000e0aa4021834b004d001e152800100ee008c2eb8181001a001406080090106397416d82f305ea0a9c2c780330b860adc0338537025e0c1c0038631002e3012006c2f906060674040800d016e005c00083f500463004314861d180a301c3258028801b000403b82a5000a00041fa819d0e460c0c05b80c100460024006813300fa0ad416c80f30c962bec025400d854a00040608c46800f0a9400080c10046049c2ae4005854a004400080c1000a003c1fd40058022000401184db00ee001c002802d007a00fc006801d009e08cc020804f0062003401f8227038d013e182803e803b00040118009009e007404983c306ee084c1828e16803b00040118009003a384405a404f8002008c0048095003a0e2c109400d854a00fc0bf803900220004060800d07f5010600481fd058100fe1528011000200fc00380c1008100fe01680110002008c2eb8077001200fc39e818505b6084c17c8146807f0a94008803d005a00e400080770046175c26d8007051200140608009076e0ec41a388251c7a084c2b5859105fe0b6c29c8247007e0a9400080c10046012e2d8855c807f000401180b70196037c3148100807b0a9401680110002008c2eb800705120014060800906060bd40738301030a1cf41d8803109160fbc14d85df057a0b0416c81fd006e0b1404f80cb013a029c22b86b28063000403b823d000d00b615280390022000401185d7018200240188199005900c6008800100ee008c2eb80f7054a00e400880010046175c03b80c10afe00b2008c01100020dbc0034011807200040388023000e00241be80110062083c10882910ce900c6152800100ee161400487ad00e2008c26d85d7007e0fb471d4011854a0004060807703c2001c1be8031004600241968585000a0bb43d680710bae136c224803d041e084c01f8e3b07ba177c2fc8421018a0b6c16280d90196045c008403d854a078400485850cea17e401e81f9018a3a241628017055d00f6000802304b2002201cc099000100c600080090f5a008c26d85d7000e0a241528533070e165a008c3150c2a1aea003c2a500020014018860f000e0a3401180770bae009c0088509092500c61528007051a09cc00280010046002403b85d7036a009c1db873d030a0b6c15e40278002008c374805e800f0a94146827306aa000418780c1004601dc2eb84d505ea1d1c39e83b7073601e410a400580020d2c0254001854a00240188039007a09b418787ad0002041400282db05e6163c3aa800705720af40e084290245001e136843708620aec1c48190800b0a94003803900620004082803d09ba06040b3830f089201d401380a50009009e00b865302e604545334005854a001c0188181000204140b3803d14d2045403f83110d361ab457585f8800300f4000808b004100061528031007a0c3c235800900020b6c002806903d5001615280310012000401e82db061e11ac15c806b03d500061528031007a0c3c235803901ce00140c081310002009c03a811f167a14b409a403d8062089c0fd80390aca0414002803d009e2bec01b83c90116355460480d518ad013e0188565020a0604004804f00d6000416d81690571013e0188565020a0604027800187960002027c031044e00e405c8565020a001400482f505b602c4301801701422fea01ec2a50062159414f828d089200e408280e7000a089c0c080bd007a11e4067808d0972045c21786b11bbe074c20f883908e60bc4042403b861a245a01cc2f9006300c42ec80390b0a136c0578009023a01b43728194807301940578007007611ac0f58065000e))) (q (q (ReplayFast.packedGroup 4 0x39c08b802d002a027c224801702e201d404280130d361a7405e805f0d5a1b3c344874b05d61e7417a804d1086002c46a802311b2003c033401d800a00b40b6803304da0074387804900a100ce00282e9005a005418d809f000200bc154803305ba0224036403385520ba470a401d85d20282002c02d002a014c0d9824b04de001422c803a800b00b43c780530366092c137830b000200bc1e38017002a05b40198005003a0b7416b8a9f15ee018c0738117002606ac02c8bd2803b0c2c125826f006e005c6b9804f003a194c0084033802e00f402b82dd1ae600e40198c5300922ffa02bc0a311890016002804900e5014e229807508ba0c2c043802d0f1e005c1258d73171e09bc044800105ba00be04d86630055002632d8008805b089c1828076803301d40a84015815e05640b6802d002a0612005c26d07aa0c9418f8dd5001621741a0806b00a5005602b826d02b205b4185801507aa0174235817100ea026442e802f1e02023c048804d00f50056185810500ea018400c80a100290186136816f098e1c3a02ec30b08d6170c04c4057816201d422e805705e6018202bc0750cb2198c17c807d159d00fe0ac8184805b02bc016400d80de003400789d8805b02cc058802d061606cc054844901ce030c02e80410cc62b72016c03700ae) (ReplayFast.packedGroup 3 0x34383800b001f025c60a400d80060054022807504b602040038e131721002e00a803f012a023402a400780ee0fd400280a50006096c0408d5d000619640064005860601da001c013001e002c00181590062001c07d85e7002e016c0028247002b0aa4023401380161974333804a801f002c001869d0d461b34056400b860609bc0018159002e002c01880930932116407d815d1cf61a9403a8711003e0f7c02182468017000c32e8041005201c417f802a800b117400c40038366000a000c015005a001418d809f0016000417a83db06de01a41934001805a005418d809f001606cc00082f3005d002e18d8005003a)) (q (ReplayFast.packedGroup 2 0xc32c866d000a00240538a9708960bfc51740098006196433689d900ca002c004804f0ae206cc00d8a96801701dc001808104b601d40058b910cb219b40528009006a0c0c4ec400b800600840ac8707001639a40ac800b011a005c04b8c030b722faa005c25b0102003a003c00302b2001c00a808104b6) (ReplayFast.packedGroup 1 0x100060be4045818100070004012817f000a000c0558026800b0004012800302fe197433680108007002c003824700ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24300 : (runProg 6 (evenMask 217) (s24300,get4 s24300 0) p24300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h94 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4571,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z5533,Z1025,Z1025⟩,⟨(R u98 Z2171 98),Z6986,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u60 Z3005 60)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4837 u72 72) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,Z5713,Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R Z7235 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3353⟩,⟨⟨Z491,Z5155,Z491,Z491⟩,⟨(R u94 (R u93 Z1534 93) 94),Z6717,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u113 Z2549 113),(R Z7505 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨(R u80 Z813 80),Z5352,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1864,Z6837,Z1864,Z1864⟩,⟨Z2772,(R Z7770 u104 104),Z2772,Z2772⟩,(R (R Z4047 u72 72) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4707 u127 127),Z35,Z35⟩,⟨Z1114,(R Z5597 u127 127),Z1114,Z1114⟩,⟨Z2212,Z7025,Z2212,Z2212⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z267,(R Z4874 u72 72),Z267,Z267⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z7278,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨Z551,Z5188,Z551,Z551⟩,⟨(R u94 (R u80 Z1644 80) 94),Z6743,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u49 Z2587 49),(R Z7540 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3733⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨(R u98 Z1957 98),Z6869,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u103 Z2819 103),(R Z7803 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4211⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4772 u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1172,Z5623,Z1172,Z1172⟩,⟨Z2237,Z7089,Z2237,Z2237⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z321,Z5081,Z321,Z321⟩,⟨(R (R Z1412 u89 89) u95 95),Z5800,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u109 Z2412 109),Z7330,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3495⟩,⟨⟨(R u12 Z575 12),(R Z5267 u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R Z1786 u39 39),Z6772,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2645 60),Z7599,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3825⟩,⟨⟨Z971,Z5434,Z971,Z971⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6909 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u64 Z2854 64),Z7844,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4799 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1211,Z5674,Z1211,Z1211⟩,⟨Z2270,Z7161,Z2270,Z2270⟩,(R u64 Z3274 64)⟩,⟨⟨Z366,Z5120,Z366,Z366⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5856 u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2507 113),Z7385,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3569⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5314,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1828,Z6812,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R Z7664 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z3979 u72 72)⟩,⟨⟨Z998,Z5475,Z998,Z998⟩,⟨(R u45 Z2090 45),Z6952,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2933 113),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4619 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1035,Z5538,Z1035,Z1035⟩,⟨(R u98 Z2177 98),(R Z7001 u104 104),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3045⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4850 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1328 u30 30),Z5719,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2322 109),Z7242,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩,⟨⟨(R Z508 u76 76),Z5160,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1555 29),(R Z6723 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R Z7509 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3689⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5368,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u109 Z1905 109),Z6851,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z7776,Z2781,Z2781⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4731 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1138 94),Z5602,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2218,Z7042,Z2218,Z2218⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z283,(R Z4890 u72 72),Z283,Z283⟩,⟨Z1374,(R Z5752 u127 127),Z1374,Z1374⟩,⟨(R u109 Z2360 109),Z7285,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩,⟨⟨Z557,Z5204,Z557,Z557⟩,⟨(R u98 Z1749 98),(R Z6752 u88 88),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2591 49),(R Z7544 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩,⟨⟨Z930,(R Z5407 u127 127),Z930,Z930⟩,⟨(R u98 Z1969 98),Z6875,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u103 Z2832 103),(R Z7809 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4783 u72 72) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R Z5637 u127 127),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨Z2242,Z7093,Z2242,Z2242⟩,(R Z3183 u30 30)⟩,⟨⟨(R u103 Z342 103),Z5093,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5809,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2435,Z7344,Z2435,Z2435⟩,Z3505⟩,⟨⟨(R u12 Z585 12),(R Z5284 u127 127),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1791 u39 39),Z6793,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2660,Z7618,Z2660,Z2660⟩,Z3860⟩,⟨⟨Z985,(R Z5442 u127 127),Z985,Z985⟩,⟨Z2043,Z6913,Z2043,Z2043⟩,(R u64 Z2858 64),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4809 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1216,(R Z5692 u127 127),Z1216,Z1216⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7180 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z375 u16 16),Z5127,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1473 29),Z5864,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),Z7395,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩,⟨⟨(R u80 Z712 80),Z5323,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1838,(R (R Z6821 u88 88) u104 104),Z1838,Z1838⟩,⟨Z2734,(R Z7683 u88 88),Z2734,Z2734⟩,(R Z3994 u72 72)⟩,⟨⟨Z1002,Z5492,Z1002,Z1002⟩,⟨(R u109 Z2121 109),(R Z6959 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2959 60),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4671 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),Z5575,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2189,Z7007,Z2189,Z2189⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z221 65),(R Z4855 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1344 94),Z5732,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 Z2332 45),Z7259,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3384⟩,⟨⟨Z512,Z5173,Z512,Z512⟩,⟨(R u29 Z1565 29),Z6728,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z7515,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5375,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1924,(R Z6857 u104 104),Z1924,Z1924⟩,⟨Z2785,Z7784,Z2785,Z2785⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4757 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z5608,Z1148,Z1148⟩,⟨Z2222,Z7057,Z2222,Z2222⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z294 u72 72),(R (R Z4897 u72 72) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,(R Z5773 u127 127),Z1394,Z1394⟩,⟨(R u45 Z2383 45),Z7309,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3463⟩,⟨⟨(R Z561 u76 76),(R Z5246 u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u98 Z1756 98),Z6757,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2605 113),Z7555,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩,⟨⟨Z934,(R Z5417 u127 127),Z934,Z934⟩,⟨(R u103 Z2019 103),Z6890,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 Z2845 64),Z7820,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4788 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,Z5648,Z1203,Z1203⟩,⟨(R u60 Z2250 60),(R Z7120 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3237⟩,⟨⟨(R Z347 u72 72),(R Z5101 u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5838,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u80 Z2474 80),(R Z7362 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3531⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5299,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u103 Z1809 103),(R Z6798 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2667,(R Z7637 u88 88),Z2667,Z2667⟩,Z3875⟩,⟨⟨Z990,Z5458,Z990,Z990⟩,⟨Z2049,(R Z6924 u104 104),Z2049,Z2049⟩,(R (R Z2887 u104 104) u128 128),Z4427⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4821 u72 72),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1221,Z5700,Z1221,Z1221⟩,⟨(R u45 Z2297 45),(R Z7203 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩,⟨⟨(R u65 Z441 65),Z5139,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z5997 u104 104),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u113 Z2519 113),(R Z7493 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩,⟨⟨(R Z746 u16 16),Z5335,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u98 Z1847 98),(R Z6826 u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2750,Z7703,Z2750,Z2750⟩,(R Z4007 u72 72)⟩,⟨⟨Z1006,(R Z5502 u127 127),Z1006,Z1006⟩,⟨Z2136,(R Z6975 u88 88),Z2136,Z2136⟩,Z2978,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4701,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,(R Z5583 u127 127),Z1096,Z1096⟩,⟨Z2207,(R Z7013 u104 104),Z2207,Z2207⟩,(R u60 Z3055 60)⟩,⟨⟨Z256,(R Z4864 u72 72),Z256,Z256⟩,⟨Z1349,Z5739,Z1349,Z1349⟩,⟨(R u45 Z2336 45),(R Z7266 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3427⟩,⟨⟨(R u12 Z522 12),Z5181,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1569 29),(R Z6736 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),Z7533,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3718⟩,⟨⟨Z894,Z5380,Z894,Z894⟩,⟨(R Z1947 u34 34),(R Z6861 u104 104),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2810 u39 39),Z7794,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4767 u72 72) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,Z5615,Z1160,Z1160⟩,⟨Z2230,Z7084,Z2230,Z2230⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z298,Z5073,Z298,Z298⟩,⟨(R (R Z1407 u89 89) u95 95),Z5781,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u45 Z2395 45),Z7314,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩,⟨⟨(R u12 Z568 12),Z5258,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6767 u88 88),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2615 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3800⟩,⟨⟨Z960,Z5427,Z960,Z960⟩,⟨(R u103 Z2023 103),Z6904,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u64 Z2849 64),Z7833,(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4794 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1207,Z5661,Z1207,Z1207⟩,⟨(R u60 (R u12 Z2258 12) 60),Z7143,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z359,Z5113,Z359,Z359⟩,⟨Z1441,Z5848,Z1441,Z1441⟩,⟨(R u49 Z2495 49),(R Z7372 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3547⟩,⟨⟨Z671,Z5308,Z671,Z671⟩,⟨Z1824,(R Z6806 u88 88),Z1824,Z1824⟩,⟨(R Z2678 u124 124),(R Z7658 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3880⟩,⟨⟨Z994,(R Z5463 u127 127),Z994,Z994⟩,⟨(R Z2055 u39 39),(R Z6947 u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R (R Z2892 u88 88) u104 104) u128 128),Z4470⟩⟩,⟨⟨⟨Z164,(R Z4828 u72 72),Z164,Z164⟩,⟨Z1227,Z5708,Z1227,Z1227⟩,⟨(R u45 Z2304 45),Z7210,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3337⟩,⟨⟨(R u12 Z471 12),Z5144,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z6683,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u49 Z2524 49),Z7499,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨(R u80 Z757 80),Z5345,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1854,Z6832,Z1854,Z1854⟩,⟨Z2762,(R Z7709 u104 104),Z2762,Z2762⟩,(R Z4034 u72 72)⟩,⟨⟨Z1017,Z5519,Z1017,Z1017⟩,⟨(R Z2160 u34 34),(R Z6980 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,(R Z2995 u124 124),(R Z4550 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4587 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,Z5535,Z1029,Z1029⟩,⟨Z2174,Z6988,Z2174,Z2174⟩,(R u60 Z3006 60)⟩,⟨⟨(R Z190 u72 72),(R Z4839 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1321,Z5715,Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z7239,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨Z502,(R Z5156 u127 127),Z502,Z502⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z6719 u88 88),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u113 Z2550 113),(R Z7506 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩,⟨⟨(R u80 Z819 80),Z5357,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1869 u104 104),(R Z6848 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,(R Z7771 u104 104),Z2773,Z2773⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4718 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1116 u30 30),Z5598,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2213,Z7029,Z2213,Z2213⟩,(R u60 Z3060 60)⟩,⟨⟨Z269,(R (R Z4875 u72 72) u127 127),Z269,Z269⟩,⟨Z1368,(R Z5746 u127 127),Z1368,Z1368⟩,⟨(R u109 Z2357 109),Z7280,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩,⟨⟨Z554,(R Z5189 u127 127),Z554,Z554⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7541 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩,⟨⟨Z908,Z5403,Z908,Z908⟩,⟨Z1960,Z6871,Z1960,Z1960⟩,⟨Z2820,(R Z7805 u104 104),Z2820,Z2820⟩,Z4215⟩⟩,⟨⟨⟨Z88,(R Z4774 u72 72),Z88,Z88⟩,⟨Z1193,(R Z5624 u127 127),Z1193,Z1193⟩,⟨Z2239,Z7090,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R Z323 u39 39),Z5084,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1413,(R Z5801 u127 127),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7335 u88 88) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3498⟩,⟨⟨(R u12 Z579 12),Z5275,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1787 u39 39),Z6773,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2646 60),Z7603,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3830⟩,⟨⟨Z980,Z5437,Z980,Z980⟩,⟨(R (R u103 Z2028 103) u104 104),Z6910,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u64 Z2855 64),Z7846,(R u64 Z2855 64),(R u64 Z2855 64)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4800 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1212,Z5678,Z1212,Z1212⟩,⟨Z2273,Z7165,Z2273,Z2273⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z369,Z5122,Z369,Z369⟩,⟨(R (R Z1463 u76 76) u124 124),Z5858,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2508 113),Z7386,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3572⟩,⟨⟨(R u80 Z708 80),Z5316,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1835,Z6813,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R Z7676 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3983 u72 72)⟩,⟨⟨Z999,Z5476,Z999,Z999⟩,⟨(R u109 Z2110 109),Z6953,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2942 u89 89) u125 125),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z5540,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2178,Z7003,Z2178,Z2178⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z194,(R Z4852 u72 72),Z194,Z194⟩,⟨(R Z1329 u30 30),Z5721,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7243,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3375⟩,⟨⟨(R Z509 u76 76),Z5161,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1556 29),Z6724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7510 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3691⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5369,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u109 Z1906 109),Z6853,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,Z7777,Z2782,Z2782⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4751 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1139 94),Z5604,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2219,(R Z7045 u104 104),Z2219,Z2219⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z291,(R Z4892 u72 72),Z291,Z291⟩,⟨Z1377,(R Z5760 u127 127),Z1377,Z1377⟩,⟨(R u109 Z2361 109),Z7290,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩,⟨⟨Z558,Z5236,Z558,Z558⟩,⟨(R u98 Z1750 98),Z6753,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2602 113),Z7546,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3759⟩,⟨⟨Z931,Z5410,Z931,Z931⟩,⟨(R Z1974 u104 104),Z6876,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2835 u127 127),(R Z7810 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4784 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5641,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u60 Z2245 60),(R Z7107 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u103 Z344 103),Z5096,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u12 Z1425 12),Z5812,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u64 Z2452 64),(R Z7345 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3506⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5294,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u103 Z1796 103),(R Z6794 u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2661,Z7625,Z2661,Z2661⟩,Z3861⟩,⟨⟨Z986,Z5454,Z986,Z986⟩,⟨Z2045,Z6914,Z2045,Z2045⟩,Z2859,Z4378⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4811 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1217,Z5694,Z1217,Z1217⟩,⟨(R (R Z2292 u76 76) u124 124),Z7181,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R Z377 u16 16),Z5136,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5865 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),(R Z7489 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩,⟨⟨Z715,(R Z5326 u127 127),Z715,Z715⟩,⟨(R Z1840 u34 34),(R Z6822 u88 88),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2744,(R Z7697 u104 104),Z2744,Z2744⟩,(R Z3998 u72 72)⟩,⟨⟨Z1003,Z5497,Z1003,Z1003⟩,⟨(R u109 Z2122 109),(R Z6971 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2962 60),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),(R Z5576 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2197,(R Z7009 u104 104),Z2197,Z2197⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u65 Z227 65),(R Z4857 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1345 94),Z5734,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u45 Z2333 45),Z7260,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3385⟩,⟨⟨(R u12 Z513 12),Z5174,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1566 29),Z6729,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7516,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3712⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5376,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1927,(R Z6858 u104 104),Z1927,Z1927⟩,⟨Z2786,Z7785,Z2786,Z2786⟩,Z4163⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4761 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z5610,Z1154,Z1154⟩,⟨Z2223,Z7066,Z2223,Z2223⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z295 u72 72),(R Z4899 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1395,Z5774,Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z7311,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3464⟩,⟨⟨(R Z562 u76 76),Z5254,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6758,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2612 113),Z7559,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3794⟩,⟨⟨Z936,Z5420,Z936,Z936⟩,⟨(R u103 Z2020 103),(R Z6893 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2846,Z7821,Z2846,Z2846⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4790 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1204,(R Z5649 u127 127),Z1204,Z1204⟩,⟨(R u12 Z2251 12),Z7121,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z354,Z5104,Z354,Z354⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5841,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7365,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5301,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1815 u97 97),Z6800,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2673,(R Z7638 u88 88),Z2673,Z2673⟩,Z3876⟩,⟨⟨Z991,Z5459,Z991,Z991⟩,⟨(R Z2051 u39 39),Z6925,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R (R Z2889 u88 88) u104 104),Z4450⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4824 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1223,(R Z5701 u127 127),Z1223,Z1223⟩,⟨(R u45 Z2298 45),Z7206,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3325⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5141,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z5999 u104 104),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7494,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),Z5336,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 Z1848 98),(R Z6827 u88 88),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2754,(R Z7705 u104 104),Z2754,Z2754⟩,(R Z4023 u72 72)⟩,⟨⟨Z1007,Z5504,Z1007,Z1007⟩,⟨(R Z2157 u34 34),(R Z6976 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2989,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4702,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5586 u127 127),Z1107,Z1107⟩,⟨Z2209,(R Z7014 u104 104),Z2209,Z2209⟩,(R u60 Z3056 60)⟩,⟨⟨Z261,(R Z4866 u72 72),Z261,Z261⟩,⟨(R u94 Z1350 94),Z5741,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2337 45),(R Z7267 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3432⟩,⟨⟨Z531,(R Z5182 u127 127),Z531,Z531⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z7534,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3719⟩,⟨⟨Z900,Z5388,Z900,Z900⟩,⟨(R Z1949 u34 34),Z6863,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2812 u39 39),(R Z7797 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4768 u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1165,(R Z5616 u127 127),Z1165,Z1165⟩,⟨Z2233,Z7086,Z2233,Z2233⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z299 u72 72),Z5075,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z5782 u127 127),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u45 Z2398 45),Z7316,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3489⟩,⟨⟨(R u12 Z569 12),Z5261,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6768,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2616 113),(R Z7572 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3817⟩,⟨⟨Z962,(R Z5430 u127 127),Z962,Z962⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6905 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,Z7834,Z2850,Z2850⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4795 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1208,(R Z5662 u127 127),Z1208,Z1208⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7145 u104 104),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z360,Z5116,Z360,Z360⟩,⟨Z1444,(R Z5849 u127 127),Z1444,Z1444⟩,⟨(R u49 Z2501 49),(R Z7375 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3550⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5309 u127 127),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1825,Z6807,Z1825,Z1825⟩,⟨(R Z2679 u124 124),(R (R Z7660 u88 88) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3881⟩,⟨⟨Z995,Z5471,Z995,Z995⟩,⟨Z2056,Z6948,Z2056,Z2056⟩,Z2893,Z4495⟩⟩,⟨⟨⟨Z177,(R Z4829 u72 72),Z177,Z177⟩,⟨(R u29 Z1255 29),Z5710,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2306 45),(R Z7227 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3341⟩,⟨⟨(R u12 Z472 12),Z5146,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6713,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u49 Z2526 49),(R Z7501 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5347,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u98 Z1858 98),Z6833,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2763,(R Z7710 u104 104),Z2763,Z2763⟩,(R Z4042 u72 72)⟩,⟨⟨Z1019,(R Z5520 u127 127),Z1019,Z1019⟩,⟨(R Z2162 u34 34),Z6983,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R Z2996 u124 124),(R Z4551 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1030,Z5536,Z1030,Z1030⟩,⟨Z2175,Z6989,Z2175,Z2175⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z191 u76 76),(R (R Z4848 u72 72) u127 127),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1322,(R Z5716 u127 127),Z1322,Z1322⟩,⟨(R u109 Z2318 109),(R Z7240 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨(R Z506 u76 76),Z5158,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z6720,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7507 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3675⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5362 u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,⟨Z2774,(R Z7773 u104 104),Z2774,Z2774⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4719 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u30 30),Z5599,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2214,Z7039,Z2214,Z2214⟩,(R u60 Z3061 60)⟩,⟨⟨Z270,(R Z4887 u72 72),Z270,Z270⟩,⟨Z1369,Z5748,Z1369,Z1369⟩,⟨(R u109 Z2358 109),Z7281,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3454⟩,⟨⟨Z555,(R Z5192 u127 127),Z555,Z555⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6750,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7542 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3737⟩,⟨⟨Z921,Z5404,Z921,Z921⟩,⟨(R u98 Z1967 98),Z6872,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u103 Z2823 103),(R Z7806 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4778 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z5633,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨Z2240,Z7091,Z2240,Z2240⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z325 u39 39),Z5086,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u12 Z1416 12),Z5805,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2421 109),(R Z7336 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3500⟩,⟨⟨(R u12 Z580 12),(R Z5276 u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1788 u39 39),Z6776,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2648 60),(R Z7606 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3847⟩,⟨⟨Z983,Z5438,Z983,Z983⟩,⟨(R u103 Z2029 103),Z6911,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2856,Z4354⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4801 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1213,(R Z5679 u127 127),Z1213,Z1213⟩,⟨Z2279,(R Z7176 u88 88),Z2279,Z2279⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z372,Z5125,Z372,Z372⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5859 u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),Z7390,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5318,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z1836,(R Z6818 u88 88),Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R Z7679 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3986 u72 72)⟩,⟨⟨Z1000,(R Z5480 u127 127),Z1000,Z1000⟩,⟨(R u109 Z2115 109),Z6956,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2946,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4655,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),(R Z5541 u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z2180 98),Z7004,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u1 Z195 1),(R Z4853 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1330 u30 30),Z5723,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2329,Z7245,Z2329,Z2329⟩,Z3380⟩,⟨⟨Z510,Z5163,Z510,Z510⟩,⟨(R u29 Z1557 29),Z6725,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z7513,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3707⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5371,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6854,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2783,Z7780,Z2783,Z2783⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4752 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5606,Z1140,Z1140⟩,⟨Z2220,Z7046,Z2220,Z2220⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z292,(R (R Z4893 u72 72) u127 127),Z292,Z292⟩,⟨Z1380,Z5769,Z1380,Z1380⟩,⟨(R u109 Z2363 109),Z7307,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460⟩,⟨⟨(R Z559 u76 76),Z5242,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u98 Z1751 98),Z6755,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2603 113),Z7548,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨Z932,(R Z5411 u127 127),Z932,Z932⟩,⟨(R u103 Z2015 103),Z6887,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,(R Z7815 u104 104),Z2840,Z2840⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4785 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1200 u85 85) u95 95),Z5645,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u12 Z2246 12),(R (R Z7110 u88 88) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u103 Z345 103),Z5098,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1426 60),(R Z5813 u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2457 u16 16),Z7346,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3527⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5296,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u103 Z1798 103),Z6795,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2664,(R (R Z7635 u88 88) u104 104),Z2664,Z2664⟩,Z3866⟩,⟨⟨Z988,Z5455,Z988,Z988⟩,⟨Z2046,(R Z6920 u88 88),Z2046,Z2046⟩,(R u64 Z2860 64),(R Z4419 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4812 u72 72) u127 127),Z141,Z141⟩,⟨Z1218,Z5696,Z1218,Z1218⟩,⟨(R (R Z2293 u76 76) u124 124),Z7186,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R Z379 u16 16),(R Z5137 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5868 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2515 113),Z7490,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z724,Z5329,Z724,Z724⟩,⟨(R Z1844 u34 34),(R Z6823 u88 88),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2748,Z7699,Z2748,Z2748⟩,(R Z3999 u72 72)⟩,⟨⟨Z1004,(R Z5498 u127 127),Z1004,Z1004⟩,⟨(R u109 Z2128 109),(R Z6973 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2965,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4687,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5579,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2198,(R Z7010 u104 104),Z2198,Z2198⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z4858 u72 72) u127 127),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1347,Z5736,Z1347,Z1347⟩,⟨(R u45 Z2334 45),Z7263,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩,⟨⟨(R u12 Z518 12),Z5176,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1567 29),Z6731,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R Z7531 u104 104),Z2575,Z2575⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5377,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,(R Z6859 u104 104),Z1940,Z1940⟩,⟨Z2787,Z7789,Z2787,Z2787⟩,Z4167⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4763 u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1155,Z5612,Z1155,Z1155⟩,⟨Z2224,Z7082,Z2224,Z2224⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R Z296 u72 72),(R (R Z4900 u72 72) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,Z5777,Z1396,Z1396⟩,⟨(R u45 Z2386 45),(R Z7312 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨(R Z563 u76 76),Z5256,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6759,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2613 113),Z7562,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3795⟩,⟨⟨Z957,Z5425,Z957,Z957⟩,⟨(R u103 Z2021 103),Z6901,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,Z7825,Z2847,Z2847⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4792 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,(R Z5652 u127 127),Z1205,Z1205⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7126,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u64 Z3267 64)⟩,⟨⟨Z356,Z5106,Z356,Z356⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5842 u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u49 Z2490 49),Z7368,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3536⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5302 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1818,Z6801,Z1818,Z1818⟩,⟨(R Z2675 u124 124),(R (R Z7652 u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3878⟩,⟨⟨Z992,Z5460,Z992,Z992⟩,⟨(R Z2053 u39 39),Z6926,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128),Z4451⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4825 u72 72) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1224,(R Z5704 u127 127),Z1224,Z1224⟩,⟨(R u45 Z2299 45),(R Z7207 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3327⟩,⟨⟨Z459,Z5142,Z459,Z459⟩,⟨(R u94 (R u93 Z1528 93) 94),Z6035,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨Z2522,Z7495,Z2522,Z2522⟩,Z3645⟩,⟨⟨(R Z748 u16 16),Z5338,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1852,Z6830,Z1852,Z1852⟩,⟨Z2758,(R Z7706 u104 104),Z2758,Z2758⟩,(R Z4027 u72 72)⟩,⟨⟨Z1008,(R Z5505 u127 127),Z1008,Z1008⟩,⟨(R Z2158 u34 34),(R Z6977 u88 88),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z2993 u124 124),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5587,Z1108,Z1108⟩,⟨Z2210,Z7016,Z2210,Z2210⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z262,(R (R Z4867 u72 72) u127 127),Z262,Z262⟩,⟨Z1353,(R Z5742 u127 127),Z1353,Z1353⟩,⟨(R u45 Z2338 45),(R Z7269 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3433⟩,⟨⟨Z538,Z5185,Z538,Z538⟩,⟨(R u64 Z1624 64),(R Z6740 u104 104),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2579 49),Z7537,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3721⟩,⟨⟨Z901,(R Z5389 u127 127),Z901,Z901⟩,⟨(R Z1950 u34 34),Z6864,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u103 Z2816 103),(R Z7798 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4187 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4769 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z5618,Z1167,Z1167⟩,⟨Z2235,(R Z7087 u104 104),Z2235,Z2235⟩,(R u60 Z3076 60)⟩,⟨⟨Z300,Z5077,Z300,Z300⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z5788 u127 127),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u109 Z2409 109),Z7318,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3491⟩,⟨⟨(R u12 Z573 12),Z5264,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z7580 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨Z967,Z5432,Z967,Z967⟩,⟨(R (R u103 Z2025 103) u104 104),Z6906,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u64 Z2851 64),Z7835,(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4797 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1209,Z5670,Z1209,Z1209⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7147 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z363,Z5117,Z363,Z363⟩,⟨Z1450,(R Z5852 u127 127),Z1450,Z1450⟩,⟨(R u49 Z2505 49),Z7381,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩,⟨⟨(R Z693 u16 16),(R Z5312 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1826,Z6809,Z1826,Z1826⟩,⟨(R Z2680 u124 124),(R (R Z7661 u88 88) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3885⟩,⟨⟨Z996,(R Z5472 u127 127),Z996,Z996⟩,⟨Z2083,Z6950,Z2083,Z2083⟩,(R u113 Z2921 113),Z4514⟩⟩,⟨⟨⟨Z183,(R Z4831 u72 72),Z183,Z183⟩,⟨(R u29 Z1260 29),Z5711,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2312 45),(R (R Z7230 u88 88) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3351⟩,⟨⟨(R u12 Z475 12),(R Z5147 u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6714,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u49 Z2529 49),(R Z7503 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3652⟩,⟨⟨(R u80 Z806 80),Z5350,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u98 Z1859 98),Z6834,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2768,Z7725,Z2768,Z2768⟩,(R Z4043 u72 72)⟩,⟨⟨Z1023,Z5526,Z1023,Z1023⟩,⟨(R u98 Z2164 98),(R Z6984 u104 104),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z2998 u124 124),Z4555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1031,Z5537,Z1031,Z1031⟩,⟨(R u98 Z2176 98),Z6990,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3041⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4849 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1327,Z5718,Z1327,Z1327⟩,⟨(R u109 Z2319 109),Z7241,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3366⟩,⟨⟨(R Z507 u76 76),Z5159,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u94 Z1552 94),Z6722,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u113 Z2552 113),(R Z7508 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3679⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5366,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6850,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2776,(R Z7774 u104 104),Z2776,Z2776⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4730 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1120 u30 30),Z5601,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2217,(R Z7041 u88 88),Z2217,Z2217⟩,(R u60 Z3062 60)⟩,⟨⟨Z282,(R (R Z4888 u72 72) u127 127),Z282,Z282⟩,⟨Z1370,(R Z5749 u127 127),Z1370,Z1370⟩,⟨(R u109 Z2359 109),Z7284,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3455⟩,⟨⟨Z556,Z5202,Z556,Z556⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6751,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7543 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3741⟩,⟨⟨Z923,Z5406,Z923,Z923⟩,⟨(R u98 Z1968 98),Z6874,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u103 Z2829 103),(R Z7808 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4782 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z5636,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨Z2241,Z7092,Z2241,Z2241⟩,(R u64 Z3170 64)⟩,⟨⟨(R u103 Z341 103),Z5091,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u60 Z1417 60),(R Z5806 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7341 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3501⟩,⟨⟨(R u12 Z581 12),Z5283,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1789,Z6777,Z1789,Z1789⟩,⟨Z2651,(R Z7607 u104 104),Z2651,Z2651⟩,Z3854⟩,⟨⟨Z984,Z5441,Z984,Z984⟩,⟨Z2042,Z6912,Z2042,Z2042⟩,(R u64 Z2857 64),Z4362⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4802 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1215,Z5691,Z1215,Z1215⟩,⟨(R Z2290 u76 76),Z7177,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R Z374 u16 16),(R Z5126 u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5862 u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2511 113),Z7393,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5322,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨Z1837,(R Z6820 u88 88),Z1837,Z1837⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7680 u88 88),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1001,Z5490,Z1001,Z1001⟩,⟨(R u109 Z2116 109),Z6957,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z2958 60),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R Z5550 u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 Z2182 98),Z7006,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z218,(R Z4854 u72 72),Z218,Z218⟩,⟨(R Z1333 u30 30),(R Z5724 u127 127),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2331 45),(R Z7257 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩,⟨⟨(R Z511 u76 76),(R Z5164 u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1564 29),Z6726,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7514 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5372 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6856 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2784,Z7782,Z2784,Z2784⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4755 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5607 u127 127),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2221,Z7054,Z2221,Z2221⟩,(R u60 Z3066 60)⟩,⟨⟨Z293,(R Z4896 u72 72),Z293,Z293⟩,⟨Z1383,Z5772,Z1383,Z1383⟩,⟨Z2382,(R Z7308 u88 88),Z2382,Z2382⟩,Z3462⟩,⟨⟨(R Z560 u76 76),Z5245,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u98 Z1755 98),(R Z6756 u104 104),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3773⟩,⟨⟨Z933,(R Z5414 u127 127),Z933,Z933⟩,⟨(R u103 Z2016 103),(R Z6889 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2844,Z7818,Z2844,Z2844⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4786 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1202,(R Z5646 u127 127),Z1202,Z1202⟩,⟨(R u12 Z2249 12),(R Z7111 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u103 Z346 103),Z5100,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1427 12),(R Z5816 u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u80 Z2468 80),Z7351,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3528⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5297 u127 127),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u103 Z1808 103),Z6797,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R Z7636 u88 88),Z2666,Z2666⟩,Z3868⟩,⟨⟨Z989,Z5457,Z989,Z989⟩,⟨Z2048,Z6921,Z2048,Z2048⟩,Z2867,Z4426⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4815 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1220,(R Z5697 u127 127),Z1220,Z1220⟩,⟨(R (R Z2294 u76 76) u124 124),Z7202,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u65 Z434 65),Z5138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5871 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),Z7492,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨(R Z745 u16 16),Z5333,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u98 Z1846 98),(R Z6824 u88 88),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2749,Z7700,Z2749,Z2749⟩,(R Z4006 u72 72)⟩,⟨⟨Z1005,Z5501,Z1005,Z1005⟩,⟨(R Z2133 u97 97),(R (R Z6974 u88 88) u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2971,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4691 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5580 u127 127),Z1095,Z1095⟩,⟨Z2204,(R Z7011 u104 104),Z2204,Z2204⟩,(R u60 Z3054 60)⟩,⟨⟨Z247,(R Z4862 u72 72),Z247,Z247⟩,⟨Z1348,(R Z5737 u127 127),Z1348,Z1348⟩,⟨(R u45 Z2335 45),(R Z7265 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3395⟩,⟨⟨(R u12 Z519 12),(R Z5177 u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1568 29),Z6732,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),Z7532,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩,⟨⟨Z883,Z5378,Z883,Z883⟩,⟨(R Z1946 u34 34),(R Z6860 u104 104),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2808 u39 39),Z7792,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4766 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z5613,Z1158,Z1158⟩,⟨Z2225,(R Z7083 u88 88),Z2225,Z2225⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R Z297 u72 72),(R (R Z4903 u72 72) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1406,(R Z5778 u127 127),Z1406,Z1406⟩,⟨(R u45 Z2394 45),Z7313,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3467⟩,⟨⟨(R u12 Z567 12),(R Z5257 u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6761,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2614 113),(R Z7567 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3799⟩,⟨⟨Z959,Z5426,Z959,Z959⟩,⟨(R u103 Z2022 103),Z6903,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 Z2848 64),Z7830,(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4793 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1206,Z5653,Z1206,Z1206⟩,⟨(R u12 Z2257 12),(R Z7137 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u64 Z3268 64)⟩,⟨⟨Z357,Z5111,Z357,Z357⟩,⟨Z1440,Z5845,Z1440,Z1440⟩,⟨(R u49 Z2491 49),(R Z7370 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5305,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1823,Z6804,Z1823,Z1823⟩,⟨(R Z2676 u124 124),(R Z7655 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3879⟩,⟨⟨Z993,Z5462,Z993,Z993⟩,⟨(R Z2054 u39 39),Z6930,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4827 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1226,(R Z5707 u127 127),Z1226,Z1226⟩,⟨(R u45 Z2302 45),Z7209,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3333⟩,⟨⟨(R u12 Z460 12),Z5143,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z6681,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u49 Z2523 49),Z7496,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3647⟩,⟨⟨(R u80 Z755 80),Z5341,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1853,(R Z6831 u104 104),Z1853,Z1853⟩,⟨Z2760,(R Z7708 u104 104),Z2760,Z2760⟩,(R Z4031 u72 72)⟩,⟨⟨Z1009,(R Z5508 u127 127),Z1009,Z1009⟩,⟨Z2159,(R Z6979 u88 88),Z2159,Z2159⟩,(R Z2994 u124 124),Z4547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4706 u127 127),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1111,Z5596,Z1111,Z1111⟩,⟨Z2211,Z7020,Z2211,Z2211⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z263,(R Z4871 u72 72),Z263,Z263⟩,⟨(R Z1357 u89 89),Z5743,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2339 45),Z7275,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3434⟩,⟨⟨Z550,(R Z5186 u127 127),Z550,Z550⟩,⟨(R (R Z1627 u16 16) u30 30),Z6741,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u49 Z2586 49),(R Z7539 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3724⟩,⟨⟨Z906,Z5399,Z906,Z906⟩,⟨(R u98 Z1956 98),Z6867,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2817,(R Z7801 u104 104),Z2817,Z2817⟩,Z4210⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4771 u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1169,Z5620,Z1169,Z1169⟩,⟨Z2236,Z7088,Z2236,Z2236⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z308,Z5079,Z308,Z308⟩,⟨(R Z1410 u89 89),Z5798,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7326,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3493⟩,⟨⟨(R u12 Z574 12),Z5266,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1774,(R Z6771 u104 104),Z1774,Z1774⟩,⟨Z2628,Z7582,Z2628,Z2628⟩,Z3823⟩,⟨⟨Z970,Z5433,Z970,Z970⟩,⟨(R (R u103 Z2026 103) u104 104),Z6908,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2853,Z7840,Z2853,Z2853⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4798 u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1210,(R Z5671 u127 127),Z1210,Z1210⟩,⟨Z2269,Z7158,Z2269,Z2269⟩,(R u64 Z3272 64)⟩,⟨⟨Z365,Z5118,Z365,Z365⟩,⟨(R Z1460 u76 76),Z5855,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2506 113),Z7383,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5313,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1827,(R Z6810 u104 104),Z1827,Z1827⟩,⟨Z2681,(R (R Z7662 u88 88) u104 104),Z2681,Z2681⟩,(R Z3978 u72 72)⟩,⟨⟨Z997,Z5474,Z997,Z997⟩,⟨(R u45 Z2084 45),(R Z6951 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113),Z4515⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4836 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1261 29),Z5712,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2313 109),(R Z7231 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3352⟩,⟨⟨Z478,Z5150,Z478,Z478⟩,⟨(R u94 (R u93 Z1533 93) 94),Z6715,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u49 Z2531 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3653⟩,⟨⟨(R u80 Z807 80),(R Z5351 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u98 Z1860 98),Z6836,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2771,(R Z7769 u104 104),Z2771,Z2771⟩,(R (R Z4046 u72 72) u127 127)⟩,⟨⟨Z1024,Z5532,Z1024,Z1024⟩,⟨Z2165,Z6985,Z2165,Z2165⟩,Z2999,Z4567⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24300 ok24300)
