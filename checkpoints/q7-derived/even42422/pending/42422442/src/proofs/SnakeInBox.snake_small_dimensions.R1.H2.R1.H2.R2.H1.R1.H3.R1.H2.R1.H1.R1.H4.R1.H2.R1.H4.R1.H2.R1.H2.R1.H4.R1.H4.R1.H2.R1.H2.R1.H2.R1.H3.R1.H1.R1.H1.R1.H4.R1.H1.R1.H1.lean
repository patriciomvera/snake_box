import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 129754720993336) (lf 57349)) (node (lf 99517413499013) (lf 711654511487467548) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 123153758814262) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 138004279394384) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3187075) (lf 8707755005684329529380) (lf 9597722763)) (node (lf 103915460010125) (lf 131951865233436) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 1080987064327864416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438291503) (lf 7231952413996934955016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570224147) (lf 954862087988478004) (lf 9445777897618454413360) (lf 5570224147)) (node (lf 12148170899) (lf 8855220876281263800364) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 138003206012948) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975031351) (lf 127552879132686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301653) (lf 7084324427007554584600) (lf 1153051261475487852) (lf 31337759301653)) (node (lf 516123) (lf 954858786970566702) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 882796790993436699) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 140747555733526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3211601) (lf 140750776959046) (lf 1335443)) (node (lf 3288653861) (lf 8264925057125391384604) (lf 3288653861) (lf 3288653861)) (node (lf 97926090784102505085681668) (lf 954868682575216704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 6789041405042750504968) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472331) (lf 10200834072) (lf 9445525690541763067942) (lf 13758472331)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 1130511267736879112) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 1044909887320621064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 12885450816) (lf 1044936275599687736) (lf 46732801187861)) (node (lf 99517816152213) (lf 11543167020) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 12348489755) (lf 14564384981) (lf 14564384981)) (node (lf 17248985273) (lf 972878684111699982) (lf 17248985273) (lf 17248985273))) (node (node (lf 119309428007049) (lf 810731500642664472) (lf 119309428007049) (lf 119309428007049)) (node (lf 1400987) (lf 7896071253637961613364) (lf 1400987) (lf 1400987)) (node (lf 12987084341976450695248) (lf 1153012774474874918) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3473693) (lf 8560117995003019984918) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 140753058660456) (lf 13221601413)) (node (lf 3825606665) (lf 954848888547098652) (lf 3825606665) (lf 3825606665)) (node (lf 127008023044231) (lf 14227767368) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 96766150443016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750407) (lf 783715955963707422) (lf 1062968270456193062) (lf 25840603750407)) (node (lf 8781505959783715651750) (lf 7527136360068471586846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 747674506507804684) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 9395896332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 14362632278) (lf 1107993268392165444) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 954857687458938924) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 16846225512) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 127553281785876) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 105563317338136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 1107982275759226928) (lf 827427) (lf 827427)) (node (lf 3457325) (lf 14496858148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 7305703376888051138596) (lf 11208302727)) (node (lf 26941055082509) (lf 85770363273244) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 13691240524) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 8707601867903835865096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911367) (lf 918828892922937388) (lf 891809488611885104) (lf 96217938911367)) (node (lf 106114751783085) (lf 954849990877544478) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1130494775464869902) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 792710505600253964) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546408279781031942) (lf 702645108377616408) (lf 9445795924111591833670) (lf 84023517546408279781031942)) (node (lf 3825655833) (lf 7527136368864564609070) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 141303352131776) (lf 8560181044298291658772) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459918) (lf 1008889887871205400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105565935485086) (lf 117653516124214) (lf 105565935485086) (lf 105565935485086)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 140748629475366) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 108864805060676) (lf 1106053)) (node (lf 1026915284114751620) (lf 774704902646890524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620096901296) (lf 918839882200711232) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 138005084799056) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 8707908128071660404772) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 774706000950558750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1130480481410842632) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 8560117987306438590472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 105564055535670) (lf 9445840948013237714992) (lf 12013723795)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 792718756635082774) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 140747018862606) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1261021641035644936) (lf 8855211858086892765208) (lf 9445804952201567518828) (lf 1261021641035644936)) (node (lf 1564861) (lf 8855446057362144362542) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 91269867634726) (lf 8523620447) (lf 8523620447)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3391829) (lf 15972810832) (lf 872488965)) (node (lf 3825606695) (lf 810733698457960476) (lf 3825606695) (lf 3825606695)) (node (lf 117111747289221) (lf 8855446067257749012544) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 7305577260705321746440) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 711654507528044572) (lf 8560118003799113007142) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 810734797969588254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855441318030) (lf 138003205914632) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695761) (lf 1044953869933412360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235091) (lf 131954482479176) (lf 1062968271664152632) (lf 117108257235091)) (node (lf 134702591025317) (lf 7896071249239915102252) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 13154607172) (lf 14564384921) (lf 14564384921)) (node (lf 17248887001) (lf 118756785913870) (lf 17248887001) (lf 17248887001))) (node (node (lf 7969822186296669536392) (lf 864774695634255896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548349) (lf 918833285130944564) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922192) (lf 1130511270421233712) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3408159) (lf 891795194960723990) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 10920724719606016802824) (lf 85770363125788) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 40136939708425) (lf 15033172040) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9127460872) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 86866250981406) (lf 9003074048749571244070) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 105563719991326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 1130500272888872972) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856689) (lf 140746884644876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 1153040265017032772) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 123156845821996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608356753915930) (lf 16375832692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634616894) (lf 6493992585651732906004) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990878240020267148) (lf 1080947480969412632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 876611) (lf 138001057972280) (lf 876611) (lf 876611)) (node (lf 3408175) (lf 134151425392676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7305739405685070168100) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 112160655638556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663115) (lf 8855446078252865290324) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 747672310303211528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722761) (lf 11543273516) (lf 118759067615280) (lf 9597722761)) (node (lf 132504104607919) (lf 963857190132301854) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 9445561705045130936332) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 85772107743256) (lf 134154915053648) (lf 118208171548823)) (node (lf 4362543129) (lf 8855301942174068244526) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 6346391615862070296604) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241712) (lf 963882476215304246) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 11811815472) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 129755526299716) (lf 1597573)) (node (lf 3691372583) (lf 8855211860285916020764) (lf 3691372583) (lf 3691372583)) (node (lf 680003) (lf 7822338327135587500096) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 138004280311912) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888517) (lf 3506559) (lf 9445795905419894161444) (lf 24740957888517)) (node (lf 8707709976289488437388) (lf 8264916051025648255006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 738675560167014408) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 972885280778911752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15944596496403) (lf 1597494) (lf 8560172056890246201400) (lf 15944596496403)) (node (lf 31339638464533) (lf 8855247897879028072492) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 11007123492) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001705) (lf 7231862345302922264590) (lf 17249001705) (lf 17249001705))) (node (node (lf 84122774184073) (lf 7084333434206809341976) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 11677974574) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 1130531060959739942) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 747680006884605974) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 15839461484) (lf 4630618117)) (node (lf 7046897703) (lf 7822230220953321111580) (lf 7046897703) (lf 7046897703)) (node (lf 1026937276495052932) (lf 1080969472141819968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758734477) (lf 864776894858919964) (lf 972885282792177702) (lf 13758734477)) (node (lf 105015240155303) (lf 810734802801426462) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 9445777875628221857800) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516339658901) (lf 1080976073842098252) (lf 8781713129760258621496) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 864785694911365164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272217) (lf 16845946950) (lf 15101272217) (lf 15101272217)) (node (lf 1153056760913527000) (lf 8559964871516177481748) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 253979) (lf 1080947480969265176) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 12080185396) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 118759068229680) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522847) (lf 1044917583902015510) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 6494001601647080685604) (lf 4764803079)) (node (lf 11745468587) (lf 7896071240443822080028) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 7896161338824648720460) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 134149546344456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 13087522846) (lf 8560118009296671146032) (lf 11745222791)) (node (lf 62125695688749) (lf 10603790366) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309182611) (lf 85221547048972) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014896) (lf 7305649320498383061004) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 47830433718291) (lf 16107724912) (lf 118760544010310) (lf 47830433718291)) (node (lf 93696104730989123407757334) (lf 98967723868206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 17181925504) (lf 2056413) (lf 2056413)) (node (lf 70927023743073) (lf 7231916391796985692180) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 105557948629046) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130533261190987832) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 101166210285606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 9445561718239270469668) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 8855392004271011168284) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921869) (lf 1080980467258097748) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994218402152620) (lf 9445480638052814864392) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96766553849992) (lf 918829992434565166) (lf 1153018270220681264) (lf 96766553849992)) (node (lf 16174686381) (lf 131951999451166) (lf 16174686381) (lf 16174686381)) (node (lf 9002984002601856041108) (lf 738675560972320788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662549) (lf 1044912086343876620) (lf 16443662549) (lf 16443662549))) (node (node (lf 711652314142883974) (lf 711652308840333336) (lf 1153049056546455632) (lf 711652314142883974)) (node (lf 12953526425) (lf 11677532206) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 1130533259848810532) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 108861718052886) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 7084261378811794538524) (lf 1400995) (lf 1400995)) (node (lf 11806492703664571351088) (lf 1080980466318344246) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852597349) (lf 138003206422598) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 130853695766576) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 14497136710) (lf 1597575)) (node (lf 126455515504802) (lf 7084333436405832597532) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728707) (lf 918839885556187200) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797112474035109892) (lf 864774695634100248) (lf 8560081975002093977638) (lf 9887797112474035109892)) (node (lf 61026184060967) (lf 783713200205316126) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 1130500272620437512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946257) (lf 972886380290555912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190542357) (lf 1008911880586788928) (lf 891813886658396216) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 918828887084285996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 16845684774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798329) (lf 747675608838094862) (lf 16577798329) (lf 16577798329))) (node (node (lf 119309428007063) (lf 95667712540696) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056383) (lf 1080962874132054068) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130534359494672422) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 9076590800270807924758) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 17181638784) (lf 11074084997)) (node (lf 7046832165) (lf 810733703289798684) (lf 7046832165) (lf 7046832165)) (node (lf 12027736542807803314182) (lf 1080976068271767624) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 972859992011096072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 10469531676) (lf 1044926379995037734) (lf 112711552966797)) (node (lf 131403519221903) (lf 1008893184392478750) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078755400) (lf 698139315498287116) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 111225898279995991730552880) (lf 90169349013516) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136316053) (lf 14228414548) (lf 9445624786226239815748) (lf 117110136316053)) (node (lf 31339772796951) (lf 112161729380396) (lf 31339772796951) (lf 31339772796951)) (node (lf 761931) (lf 2056272) (lf 761931) (lf 761931)) (node (lf 1153056760108089528) (lf 107762072190996) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269907) (lf 7527136356769936703512) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 112162266251316) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652184) (lf 1062946279485440048) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326247) (lf 101166076067876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 954848888547246108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532530700077023300) (lf 117661435084876) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13429734148749317144620) (lf 6493992579054663139336) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1433743) (lf 94568939175980) (lf 7305793455477668479024) (lf 1433743)) (node (lf 4362477613) (lf 8855355976573503766558) (lf 4362477613) (lf 4362477613)) (node (lf 12544308438262509879364) (lf 1130531059214909452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011597586608) (lf 6494001588452941152268) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 47832447000599) (lf 1032259) (lf 1044953874094161990) (lf 47832447000599)) (node (lf 3825655861) (lf 1008901980485500974) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 792723704772952100) (lf 2056415) (lf 2056415)) (node (lf 17248952545) (lf 972878684514353172) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572064459407374) (lf 117657945423896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 1008911876090232886) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 138001863278660) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 127554489745446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268778631) (lf 3211639) (lf 8781532974780047196196) (lf 10268778631)) (node (lf 97318390243469) (lf 117658213859356) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 131955757547606) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 792708306576998408) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11812323464) (lf 11677491246) (lf 1108004267401068592) (lf 11812323464)) (node (lf 3691421747) (lf 7527055302971760164908) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 85222083919892) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 90169483231246) (lf 16443416757) (lf 16443416757))) (node (node (lf 963857191877664902) (lf 86871619387416) (lf 1153055653616320592) (lf 963857191877664902)) (node (lf 499739) (lf 112161863598126) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 792724804284579878) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 129752439291926) (lf 3514795) (lf 3514795))) (node (node (lf 6778429477) (lf 7895918118056491204636) (lf 6778429477) (lf 6778429477)) (node (lf 141300197728441) (lf 14362001462) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1130534361642156102) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 108863999754296) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 130854232637496) (lf 90117)) (node (lf 125906229502117) (lf 6641602571436743295004) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 16107044918) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 129752774836304) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3219847) (lf 1044953871812460580) (lf 11476770955)) (node (lf 130304812884133) (lf 10470015004) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 15033417824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 1080962877555081268) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 1044920335634071572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798700558169410289718) (lf 129751902421006) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301641) (lf 774702703623634968) (lf 8781713156148537688168) (lf 31337759301641)) (node (lf 1007679) (lf 8265105211006091182126) (lf 1007679) (lf 1007679)) (node (lf 1008927826794610844) (lf 882796796832153638) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1769552) (lf 1597587)) (node (lf 3825524773) (lf 8855220867485170778140) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 8855401031261475225664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 8559928836122088685576) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 10939990040) (lf 7231952430489609371686) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 8855220868584682405918) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040648847) (lf 1130512367248523272) (lf 16040648847) (lf 16040648847)) (node (lf 70926084202577) (lf 1062924286098538504) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980840614172431630340) (lf 13087801408) (lf 1062950674377605176) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 94566456148012) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441764505) (lf 12349300792) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443580633) (lf 8560117990604973473806) (lf 16443580633) (lf 16443580633))) (node (node (lf 828746454143238280) (lf 8264952076524132401176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 8265006135112823734324) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 828759098861748272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 882787995705966614) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 130857722298476) (lf 11074183301)) (node (lf 7046897713) (lf 963856087936057372) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575395639430) (lf 1080981565829988424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 101164197019656) (lf 16175145191) (lf 16175145191))) (node (node (lf 1215988393071165446) (lf 89620801306654) (lf 1153040263003766822) (lf 1215988393071165446)) (node (lf 8781442908838841073806) (lf 7896071241543333707806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 127552744914956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 1153029265336959044) (lf 7822122132367603810436)) (node (lf 65424633258023) (lf 117659287601196) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 15838961772) (lf 680011) (lf 680011)) (node (lf 70927023792239) (lf 129752305074196) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10478164998020038606860) (lf 864774699795087384) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864795044384964764) (lf 8855401024664405458996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 876647) (lf 1153018272033013808) (lf 876647) (lf 876647)) (node (lf 3506477) (lf 127554355527716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 972874287541518372) (lf 13355786375)) (node (lf 59926672416805) (lf 7822338307344378200092) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 8855401042256591503444) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 9445471630853560107016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 918841537910636588) (lf 972886382974910512) (lf 10671480967)) (node (lf 11879702701) (lf 8265105202209998159902) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 1130511268139532302) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 972874285930905612) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 7084252369413516525592) (lf 127557845188688) (lf 87421443301523)) (node (lf 4362543157) (lf 7822284274044454305838) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 118758262923300) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 1044916484390387732) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 131951596797976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 589878) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1062957274601717828) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 101166881374256) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 13153992772) (lf 1138821)) (node (lf 1026919682161262724) (lf 7527046286976412385308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 1080969471201968192) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 138005219033168) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3408255) (lf 8781695104366632828964) (lf 1155085)) (node (lf 8707655931444491223180) (lf 7084324430306089467934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1130481580922486792) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 8707691939896383438856) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 131952334995510) (lf 7305793459875714990136) (lf 14161207443)) (node (lf 31339638579237) (lf 7527082324569524437036) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 1130511268676403222) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001717) (lf 6125057700878335901710) (lf 17249001717) (lf 17249001717))) (node (node (lf 1261038683667218452) (lf 94568200896536) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 137999850012710) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 8781388851895389683734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 16509747280) (lf 1409359877)) (node (lf 3288653833) (lf 7084360458003596869660) (lf 3288653833) (lf 3288653833)) (node (lf 1026937276964839618) (lf 123158187999296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257831) (lf 666607517010395144) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 878288799225069596) (lf 8707691956389057855526) (lf 13758472325)) (node (lf 91277957943850287122137102) (lf 7527082316872943042590) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130856783528078) (lf 1044920334828765192) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695729) (lf 1062968268442927112) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339626131) (lf 1335368) (lf 1153040264211726392) (lf 99516339626131)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 13154345028) (lf 15101272277) (lf 15101272277)) (node (lf 17248886969) (lf 1152999578523009038) (lf 17248886969) (lf 17248886969))) (node (node (lf 972878684850667656) (lf 83567715991576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575925) (lf 954862082686779444) (lf 4362575925) (lf 4362575925)) (node (lf 1585337444088905808) (lf 891809493645049904) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3440927) (lf 972886381230080022) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 140753461313646) (lf 1006706695)) (node (lf 10920940896786848202788) (lf 864776895194464284) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874311) (lf 16107044936) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 14496628744) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 963857187447791646) (lf 9445795906519405789222) (lf 11745222795)) (node (lf 1450033) (lf 864777998329970718) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 6493992581253686394892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7822230220957885309060) (lf 15033983072) (lf 8707908145663846449220) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 131952938975276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 16510050422) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186097745982) (lf 972868788909555732) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990895282651873428) (lf 10201137176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 131953475846196) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 138003206307896) (lf 942147) (lf 942147)) (node (lf 3457327) (lf 135250937036836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 972878685588095012) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 918820094346887196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 972868788104249352) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879440525) (lf 13087637548) (lf 1044931877553176624) (lf 11879440525)) (node (lf 16174686383) (lf 8855446048566051340318) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406084) (lf 1130533258372415502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675403390463148084) (lf 972885281047347212) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118207768879239) (lf 702645113209454616) (lf 140751984918608) (lf 118207768879239)) (node (lf 106115288703129) (lf 105564793733166) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 1130531060825522212) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 96767089967126) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 11806492703664705601592) (lf 1080976068271767606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 14496956464) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 135253084520516) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 7896125303430559924288) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 134154915373172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143932933) (lf 3539327) (lf 6789194543922755797030) (lf 42333143932933)) (node (lf 1433647) (lf 8855211861385427648542) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 747682759421771784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 105564055601216) (lf 8707746009480191049784) (lf 29139004465171)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 16845668388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001689) (lf 7305649321597894688782) (lf 17249001689) (lf 17249001689))) (node (node (lf 119307280507029) (lf 7527055291976643887128) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564851) (lf 864790088797044788) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1062940781927301158) (lf 15101321431) (lf 15101321431)) (node (lf 3375385) (lf 972868789043773462) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 15973679214) (lf 4630683653)) (node (lf 7046750217) (lf 7896017197248293535772) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172895966150788) (lf 12885934144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 6124994647185017716744) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 918823944650850332) (lf 8707745999584586399782) (lf 95118293049477)) (node (lf 97318524477583) (lf 864777994169139230) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418185) (lf 1130537656016338952) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153425) (lf 8781713103371979554824) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117108525703317) (lf 13691543628) (lf 9445795916415010439224) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 11543314476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905638552) (lf 655387) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1153056760913526968) (lf 90169885884436) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 221203) (lf 10200989720) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 98964502806580) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942040) (lf 138003206242352) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 8707908120375079010326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 11611234443) (lf 8855301932278463594524) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8855392030659290234956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 135249057988616) (lf 1941613) (lf 1941613))) (node (node (lf 1171591) (lf 783720904101576748) (lf 8707691961886615994416) (lf 1171591)) (node (lf 4362477615) (lf 86869874901022) (lf 4362477615) (lf 4362477615)) (node (lf 8929188018558074372242) (lf 137998105182220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587504) (lf 972867688861040652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 17044108140551) (lf 131949851967523) (lf 1044943972181082182) (lf 17044108140551)) (node (lf 93696104730988573316399126) (lf 864786790262161454) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 747687700647411739) (lf 1810587) (lf 1810587)) (node (lf 70927023743041) (lf 7231952420594004721684) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10551816850382935736334) (lf 8855392002071987912728) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 918839882200645686) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1107986673805738040) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 107763280150566) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3228021) (lf 7305793448880598712356) (lf 1122313)) (node (lf 95119232770189) (lf 116558702215196) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 14228111444) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 6789194527430081380360) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9530605704) (lf 1080959579020197934) (lf 1044953872617766960) (lf 9530605704)) (node (lf 16174817457) (lf 1080950780444147742) (lf 16174817457) (lf 16174817457)) (node (lf 9003002017000365523092) (lf 747682760227078164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 1062926485121794060) (lf 16443662517) (lf 16443662517))) (node (node (lf 7895918115861830975622) (lf 7895918115857467949080) (lf 1071986461069115472) (lf 7895918115861830975622)) (node (lf 105565532881048) (lf 95665967923246) (lf 105565532881048) (lf 105565532881048)) (node (lf 6241820701) (lf 1071946878649925659) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 10066984982) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 711654507863588892) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 14227767350) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1044943975603830854) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 135251742343216) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 127556637229126) (lf 1204363)) (node (lf 1035923583015338118) (lf 7527055294175667142684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1153059508886437992) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 864780748853870616) (lf 8707655927592038826022) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 7084333437505344225310) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 828747552714588168) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946225) (lf 8707754990291166740488) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 1080969474624847936) (lf 972886383511781432) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 954857684640120876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 11812429872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577667257) (lf 972868788506902542) (lf 16577667257) (lf 16577667257))) (node (node (lf 101715094446217) (lf 783709906502271000) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 12080037940) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1130537658029604902) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 9445525681745670045718) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 129757942218856) (lf 13221568645)) (node (lf 3825508361) (lf 864776894657511452) (lf 3825508361) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 13690830920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8559964864919107715080) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 13087506460) (lf 1062940778772955174) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 1080950779504148510) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256791060552) (lf 1130484879725854732) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192107241) (lf 91268860657676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 14227767363) (lf 118760409792580) (lf 99516339626117)) (node (lf 65424767508531) (lf 918828890439909420) (lf 65424767508531) (lf 65424767508531)) (node (lf 778323) (lf 1769627) (lf 778323) (lf 778323)) (node (lf 1153055660596461752) (lf 108861583835156) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1269899) (lf 7822284261949826400280) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 918833288486420532) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1130533260654116912) (lf 843877) (lf 843877)) (node (lf 3457321) (lf 107763145932836) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 1417261) (lf 963856087936204828) (lf 1417261) (lf 1417261)) (node (lf 12101424440460528091144) (lf 123158993305676) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 110016382146554406048989228) (lf 6789140484234552836104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911371) (lf 864785690750451747) (lf 882802289357127728) (lf 96217938911371)) (node (lf 7583703085) (lf 112160789856286) (lf 7583703085) (lf 7583703085)) (node (lf 12544200348022960848916) (lf 1062934733606715404) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913395) (lf 8707610877302113878028) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 1597566) (lf 1062968272603676742) (lf 30238650327059)) (node (lf 31339772813337) (lf 11677384750) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826971) (lf 1130500274499485732) (lf 1826971) (lf 1826971)) (node (lf 17248952513) (lf 9076680871163843870740) (lf 17248952513) (lf 17248952513))) (node (node (lf 855771350710796430) (lf 963853891597418520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 1080969471201902646) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 118760410406980) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 129753513033766) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 9076680879959936892964) (lf 10268778629)) (node (lf 130304007577765) (lf 963856090620674076) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1080981566769725526) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 972874285662470152) (lf 1957999) (lf 1957999))) (node (node (lf 11812307080) (lf 13087653934) (lf 1153040263674855472) (lf 11812307080)) (node (lf 3557187603) (lf 7822203208151649861676) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672326) (lf 137998642053140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 134705544077493) (lf 91268994875406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963857191810515078) (lf 711652312464211992) (lf 1062977069904658536) (lf 963857191810515078)) (node (lf 1007677) (lf 918829989951537198) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 130851950936086) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338053) (lf 8264852999531353325596) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197728433) (lf 117656200593462) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 1130538759688732742) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 12348686392) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155659) (lf 3211591) (lf 135252279214136) (lf 155659)) (node (lf 810742502000967812) (lf 774704901438930972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151792) (lf 131949851967542) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 138004547862608) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3416479) (lf 1062968270321975332) (lf 13624254603)) (node (lf 130303739076749) (lf 6420241643651337650206) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 16107159664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 828737103596027912) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 12080930868) (lf 9445795912016963928112) (lf 12013707411)) (node (lf 16308920467) (lf 783720901618548780) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 1130531059751780372) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 130851414065166) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 7527046284777389129752) (lf 9445795942803289505896) (lf 31337759285257)) (node (lf 417835) (lf 117659421818926) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7231862349700968775702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 15570108496) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 95667980976156) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 117660629778496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 81372987424776) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 10201096216) (lf 828753596270444582) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783528134) (lf 137997836746760) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 1098953083654373384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657363) (lf 112163272884296) (lf 1071957873766563896) (lf 86321931657363)) (node (lf 103916265447589) (lf 7527136367765052981292) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 16845832248) (lf 15101272279) (lf 15101272279)) (node (lf 16443580601) (lf 972885281181564942) (lf 16443580601) (lf 16443580601))) (node (node (lf 972861642219094152) (lf 98966247473176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056347) (lf 8855301945472603127860) (lf 2056347) (lf 2056347)) (node (lf 1585337444088922204) (lf 1130504673351368752) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522845) (lf 972885281718435862) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 135255768875116) (lf 13221666949)) (node (lf 7046832137) (lf 1008892084880850972) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453701) (lf 14362001480) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145189) (lf 107761266884616) (lf 16175145189) (lf 16175145189))) (node (node (lf 1215997189164187654) (lf 86865915330590) (lf 8707908129171172032550) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 8265006123018195828766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102158438002440724053245970) (lf 1130494775330652172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419363505) (lf 129751768203276) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230220957885309074) (lf 15033172003) (lf 1044953873959944260) (lf 7822230220957885309074)) (node (lf 65424633258007) (lf 963864886713696300) (lf 65424633258007) (lf 65424633258007)) (node (lf 679963) (lf 16846258284) (lf 679963) (lf 679963)) (node (lf 115457138711704186634747998) (lf 135249863294996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663780156267462668) (lf 954846689523990552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1153059505128341552) (lf 942183) (lf 942183)) (node (lf 3522861) (lf 129753378816036) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 8560081973902582349860) (lf 10134610055)) (node (lf 59926672416781) (lf 7896125283639350624284) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 6494001586253917896712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 1080958479508570156) (lf 8560181059691454447664) (lf 11745222791)) (node (lf 132503030849709) (lf 8855401012569777553438) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 118757658837006) (lf 119311307415701) (lf 119311307415701)) (node (lf 16309182643) (lf 828739302619283468) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879251) (lf 702645109585575960) (lf 129756868477008) (lf 118207768879251)) (node (lf 35737953542169) (lf 7896071250339426730030) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 118758262661156) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 8707908119275567382548) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 1080947481909264408) (lf 303139) (lf 303139)) (node (lf 70922862534705) (lf 8456306742) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 107763951239216) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 14497120324) (lf 1204357)) (node (lf 8412526040113556504708) (lf 7895981168451274506268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 12885491776) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 140754333728848) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3441023) (lf 9076843009546522525732) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 774706002158518302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 10402988040) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 9445561702846107680776) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 1335350) (lf 882806687403638840) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 7822230229749414133804) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 118757658902550) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896681) (lf 6493992582353198022670) (lf 16577896681) (lf 16577896681))) (node (node (lf 1261038683667218440) (lf 774702707247513624) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548459) (lf 1008901982499110958) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 138003206160422) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 6494001593950499291158) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 17180917840) (lf 4630585349)) (node (lf 7046832167) (lf 810733699665920028) (lf 7046832167) (lf 7046832167)) (node (lf 954875284410613892) (lf 1008911878103760960) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 972858892499451912) (lf 16577847527) (lf 16577847527))) (node (node (lf 11611119757) (lf 783715955829489692) (lf 9445561719338782097446) (lf 11611119757)) (node (lf 97318524510375) (lf 8855247890182446678046) (lf 97318524510375) (lf 97318524510375)) (node (lf 130856783495310) (lf 1130531058946473992) (lf 130856783495310) (lf 130856783495310)) (node (lf 70926084186193) (lf 1153040260990500872) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525670547) (lf 589891) (lf 8707908139066776682552) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 8855301941074556616748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622493337) (lf 16845930564) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248755897) (lf 82473304375316) (lf 17248755897) (lf 17248755897))) (node (node (lf 972878684850651272) (lf 963853888912801816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 963869282075738164) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 1130512369932877872) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473695) (lf 8560181045397803286550) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 135256305746036) (lf 1543577607)) (node (lf 1400875) (lf 7527136358968959959068) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 131949851967560) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 127552476479496) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171595) (lf 10940039198) (lf 828759093828583472) (lf 1171595)) (node (lf 3288719405) (lf 918821190503039006) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 1130511268005314572) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314353) (lf 6789140486433576091660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 16107462768) (lf 9445777908613570691140) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1080958477025542188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 16846340214) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 8707610881700160389140) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282651873420) (lf 83571340017688) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 1080962875072053300) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 140748495257636) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 8560118002699601379364) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 7896161312436369653788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 1008922873220038740) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879440521) (lf 94568939765804) (lf 1062946276331094064) (lf 11879440521)) (node (lf 12953460909) (lf 123155906297886) (lf 12953460909) (lf 12953460909)) (node (lf 8117540287063797563540) (lf 10403086356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724904574675183108148) (lf 8707754992490189996044) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532435) (lf 711652307632373784) (lf 1062977062656868432) (lf 118208171532435)) (node (lf 12953526453) (lf 864786794422992942) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 101165136543766) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 6641539521041959993372) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601584) (lf 13690830902) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876069) (lf 138001997496390) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 127555160834096) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 140750642741316) (lf 1204359)) (node (lf 127005338427527) (lf 774704906270769180) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 8855355995265201438784) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674757) (lf 702645109250031640) (lf 792724799251415078) (lf 42334217674757)) (node (lf 26941189349415) (lf 94568603549726) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062962225558880396) (lf 1130494775062216712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 9445615746041636225032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 918839888039215168) (lf 9076680890955053170744) (lf 46731190509587)) (node (lf 64325255864341) (lf 810742499382820908) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 11141341222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001657) (lf 972867688995258382) (lf 17249001657) (lf 17249001657))) (node (node (lf 101715094462601) (lf 7822203197156533583896) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 918833285130797108) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130533259983028262) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 6789194535126662774806) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 16376332404) (lf 9463472261)) (node (lf 3825606693) (lf 8855247889082935050268) (lf 3825606693) (lf 3825606693)) (node (lf 1630279) (lf 954875276826345544) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 963856087936163868) (lf 972886382303821862) (lf 112710479093893)) (node (lf 131403519221927) (lf 86866250874910) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 1130538755527983112) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 9445795890026731372552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 13690830915) (lf 891820483728162884) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 7822338316140471222316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 1269840) (lf 778333) (lf 778333)) (node (lf 1153056760913395896) (lf 96766955749396) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1286299) (lf 83571339870232) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 7822338320538517733428) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 1044931880975925296) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326245) (lf 91270471270436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 7231871364596804927524) (lf 2617368583)) (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 116561923440716) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 140746616209416) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 878297596391964716) (lf 9076626843361478115376) (lf 11745353871)) (node (lf 7583703087) (lf 7896125284738862252062) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 118757658820620) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 8560027917512914272268) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 30238650343447) (lf 1032227) (lf 1062958370958999622) (lf 30238650343447)) (node (lf 1515577) (lf 918829986595913774) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 70927023611969) (lf 7305739396888977145876) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10551960982613777399830) (lf 116558433779736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 954868679756480566) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 11140726822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899151881) (lf 3277173) (lf 972885282657959972) (lf 4899151881)) (node (lf 130303739125925) (lf 954848891365916700) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 8855446079352376918102) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 7231916385199915925512) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96766553849992) (lf 11677319203) (lf 1062968271127281712) (lf 96766553849992)) (node (lf 1080969475564880044) (lf 10604232734) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834291348) (lf 1130494775867523092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547861) (lf 1044953870201847820) (lf 16443547861) (lf 16443547861))) (node (node (lf 963857191877664914) (lf 8264852997332330070040) (lf 1153051255569743952) (lf 963857191877664914)) (node (lf 516157) (lf 7822338317239982850094) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1107975676205760539) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 14496743446) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 116556688949302) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 1130531063107223622) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 140749300564016) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 129755660517446) (lf 1335435)) (node (lf 126455045701766) (lf 7822203199355556839452) (lf 126455045701766) (lf 126455045701766)) (node (lf 46734412161093) (lf 8855392024062220468288) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 972854494452875272) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 83567716098072) (lf 9002803832771928522790) (lf 10537246859)) (node (lf 25841409253391) (lf 783713201413275678) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 1130504670667014152) (lf 16040681671) (lf 16040681671)) (node (lf 70926084202601) (lf 9445624753240890982408) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 29139004465157) (lf 12885426211) (lf 8560181064089500958776) (lf 29139004465157)) (node (lf 101716973740197) (lf 1008900880973873196) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 11812167728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985321) (lf 9445480641351349747726) (lf 17248985321) (lf 17248985321))) (node (node (lf 119307280490633) (lf 810731499434704920) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 98964502659124) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 1107976778201088038) (lf 1826975) (lf 1826975)) (node (lf 3391773) (lf 828744800177422358) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 130857453863016) (lf 10000375941)) (node (lf 7046897701) (lf 85766739247132) (lf 7046897701) (lf 7046897701)) (node (lf 15503909063) (lf 112158642372680) (lf 15503909063) (lf 15503909063)) (node (lf 7047258185) (lf 90169080578056) (lf 7047258185) (lf 7047258185))) (node (node (lf 1171471) (lf 107212853723164) (lf 1153012772662542374) (lf 1171471)) (node (lf 131403384938639) (lf 10603642910) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 10403020812) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363565) (lf 96766418878476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525670533) (lf 14228676692) (lf 1044942872669454404) (lf 117108525670533)) (node (lf 31339772698647) (lf 7896161321232462676012) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 2056408) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 9932767252) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 7896071238244798824472) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 7896161325630509187124) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1071953478740197424) (lf 876645) (lf 876645)) (node (lf 3375405) (lf 108862657576996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9445480653445977653284) (lf 9597689991)) (node (lf 26941055131685) (lf 1080949679992668188) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532530700077006856) (lf 131955086458956) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13429734148749316948012) (lf 972867688592605192) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10671480971) (lf 864785697394393132) (lf 972885283463266352) (lf 10671480971)) (node (lf 62126769446957) (lf 918821193858514974) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 1130533258238197772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896979) (lf 6789194529629104635916) (lf 7986896979) (lf 7986896979))) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 8707908146763358076998) (lf 47832447049751)) (node (lf 4362543159) (lf 95665967775790) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 828752495148040219) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 9445615752638705991700) (lf 17248821441) (lf 17248821441))) (node (node (lf 999886538786652302) (lf 8855446045267516456984) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 12885426230) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 138003206406212) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 130853024677926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 83572078723204) (lf 3277175) (lf 972886382169604132) (lf 83572078723204)) (node (lf 130304812916909) (lf 8855446047466539712540) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 14362329174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 8560081958509419560968) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 98966985687092) (lf 8707908134668730171440) (lf 1543675923)) (node (lf 7717953587) (lf 7895990184446622285868) (lf 7717953587) (lf 7717953587)) (node (lf 12617996332616565440534) (lf 118757658886164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1103514964915290292) (lf 96766553096206) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 6420241640352802766872) (lf 1071984269159415912) (lf 1253401)) (node (lf 516147) (lf 7896161322331974303790) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 828753601303609382) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 134150485868566) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 8855148809891132719132) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 1080987063388209206) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 1153059506604736582) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 14497022008) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 140749837434936) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 7084324429206577840156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231119024) (lf 1032246) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 138004682096720) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3359103) (lf 1153040262869549092) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 6641602572536254922782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 698134917183275016) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 972878683709046792) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 12080144436) (lf 9445804919216218685488) (lf 14161191059)) (node (lf 1089970077883973778) (lf 810742494550982700) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311441748119) (lf 10403102742) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 135249460641806) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428896601853558792) (lf 7822194189957278826520) (lf 9445804950002544263272) (lf 10330428896601853558792)) (node (lf 94905178124558540946620442) (lf 963865986225324078) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 972867689532129302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3375445) (lf 15838576720) (lf 1089541)) (node (lf 7046750245) (lf 783712105525526556) (lf 7046750245) (lf 7046750245)) (node (lf 125908377247941) (lf 963875881829974080) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 6051198663690790535176) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246853) (lf 13087473688) (lf 972878685722312742) (lf 10537246853)) (node (lf 91277957880799342247591950) (lf 783713205037154334) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122059348295822) (lf 118757658787848) (lf 122059348295822) (lf 122059348295822)) (node (lf 70926084186217) (lf 1152996279988125704) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516071190675) (lf 117653516124227) (lf 1153022668267192376) (lf 99516071190675)) (node (lf 101716973625493) (lf 7822284272944942678060) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 13153894427) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443449529) (lf 972886380693209102) (lf 16443449529) (lf 16443449529))) (node (node (lf 972878684850667668) (lf 810731504266543128) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 105565196386356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12987084341976450695248) (lf 882802294390292528) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359007) (lf 8707745990788493377558) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 140753327095916) (lf 13221798021)) (node (lf 7046897673) (lf 10469425180) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 117656200593480) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582820) (lf 108860778528776) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1215997190170861574) (lf 86866250719262) (lf 9445777892120896274470) (lf 1215997190170861574)) (node (lf 8781505959783715618958) (lf 8855301933377975222302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 792718755963994124) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 135249326424076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230218758660702340) (lf 15033720928) (lf 1062968272469459012) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 8855446056262632734764) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007691) (lf 15973179502) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747966) (lf 6125057704176870785044) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 846763051944411276) (lf 963853888912949272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 963869284760207412) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 1130511270958104632) (lf 843811) (lf 843811)) (node (lf 3359023) (lf 130852890460196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 9445525689442251440164) (lf 11208351879)) (node (lf 59926403915789) (lf 8855355975473992138780) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 963886876946251860) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 6789149491433807593480) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745353871) (lf 11544059948) (lf 8707755012281399296048) (lf 11745353871)) (node (lf 12953460911) (lf 117658348077086) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 1044920335231418382) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 8707691942095406694412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301511) (lf 7895909108658213191704) (lf 130856380121168) (lf 87421443301511)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 138003206144036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 90170020102166) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 10201579544) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 954875276826345526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 108863462883376) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 127556503011396) (lf 1335429)) (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 105561572573248) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 127557845606504) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 3473791) (lf 9445777891021384646692) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 16845438984) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 882780299124572168) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 548918) (lf 972885284000137272) (lf 1220629)) (node (lf 29140480991253) (lf 7896017206044386557996) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1044920335768289302) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896665) (lf 6789140487533087719438) (lf 16577896665) (lf 16577896665))) (node (node (lf 1261038683667202056) (lf 783709901670432792) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548443) (lf 131953073193006) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1044926383417786406) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 6789149499130388987926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 15571026024) (lf 1409392645)) (node (lf 3825524745) (lf 7527082315773431414812) (lf 3825524745) (lf 3825524745)) (node (lf 1026932878448541828) (lf 131954281152576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758603405) (lf 864780749122306076) (lf 882796791798988838) (lf 13758603405)) (node (lf 131403519221931) (lf 98966650126366) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071978770662473870) (lf 1130533257969762312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084186161) (lf 8707908112678497615880) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86321931657349) (lf 1597512) (lf 8781695115361749106744) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 105564659515436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368537) (lf 13288824902) (lf 14564368537) (lf 14564368537)) (node (lf 15638143161) (lf 972859992816402452) (lf 15638143161) (lf 15638143161))) (node (node (lf 237595) (lf 1008889885857595416) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 1080962874132201524) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 138000521101360) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 118757322784790) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 140753998184566) (lf 2617319431)) (node (lf 3154485291) (lf 7822284264148849655836) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1032264) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 129751499767816) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 10603749406) (lf 972878686393401392) (lf 10671480967)) (node (lf 35737416622125) (lf 963857187447832606) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1130512367516958732) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 7231862344203410636812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 17044108140563) (lf 16107044931) (lf 9445795923012080205892) (lf 17044108140563)) (node (lf 93696104703966975552176150) (lf 11543756844) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 17181139072) (lf 1810635) (lf 1810635)) (node (lf 2105473) (lf 9445480644649884631060) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 7896125281440327368728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 12080627764) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130531062167699512) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 96768163708966) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 8707691955289546227748) (lf 13356032135)) (node (lf 97318390292645) (lf 8265096193911231774748) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 131955623329876) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218402152652) (lf 8707610875103090622472) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11879424137) (lf 864786796906020910) (lf 1071953475720052784) (lf 11879424137)) (node (lf 132504104607917) (lf 1008893186406088734) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406036) (lf 9933119508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675403389523623988) (lf 118756651696140) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 118208171532423) (lf 7084261376612771282968) (lf 1071984262045827152) (lf 118208171532423)) (node (lf 12416622745) (lf 918829986596061230) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1062939680268189732) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 107762206408726) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 711654506655629340) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568816) (lf 963886874261880886) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315726437) (lf 118760544624710) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 129754184122416) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 13288210502) (lf 1335431)) (node (lf 95668720124038) (lf 783712100693688348) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 83567380447256) (lf 972874287675736102) (lf 42334217805837)) (node (lf 26941189316623) (lf 774706005782396958) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 792718755695558664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084202605) (lf 891787498379329544) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29139004497941) (lf 954868685058244672) (lf 9445615772429915291704) (lf 29139004497941)) (node (lf 64324987297813) (lf 864785690750533676) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 11141079078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798361) (lf 8560027918612425900046) (lf 16577798361) (lf 16577798361))) (node (node (lf 119307280507017) (lf 7895990173451506008088) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564827) (lf 1008905279020384308) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1071947981182058534) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 972874286601994262) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 16510550134) (lf 10000343173)) (node (lf 3288637449) (lf 98966515908636) (lf 3288637449) (lf 3288637449)) (node (lf 12027736550504451858498) (lf 963882476215304264) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 675614716265152520) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 10940022812) (lf 118758396526630) (lf 112711552835717)) (node (lf 131404458762415) (lf 918821190502891550) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 1130481581190922252) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991998988336) (lf 6051207673089068548108) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108257235077) (lf 13691805772) (lf 972886384317087812) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 8855355984270085161004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 1007696) (lf 761939) (lf 761939)) (node (lf 1108019664322756792) (lf 101165002326036) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1302683) (lf 864774696171208728) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 8855355988668131672116) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668568) (lf 1130531061630828592) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227943) (lf 96768029491236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 972868789983297572) (lf 4764852231)) (node (lf 11745452171) (lf 864776898818342940) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 954875279644983372) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144652) (lf 6125057697579801018376) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1302671) (lf 810742494416699427) (lf 9445561724836340236336) (lf 1302671)) (node (lf 62126769446959) (lf 8265060166213724373022) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804336) (lf 9076536751577721241612) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 47830836387863) (lf 1335422) (lf 1153030364848586822) (lf 47830836387863)) (node (lf 35737953558581) (lf 954858784151748654) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 747687706351681572) (lf 1827019) (lf 1827019)) (node (lf 70926084087873) (lf 828743700665794580) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10551960982613777399822) (lf 8265105198911463276568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 963875879145439286) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 107762542051396) (lf 1876131) (lf 1876131)) (node (lf 3408183) (lf 14496874534) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 8560172045895129923620) (lf 9740205143286557491204)) (node (lf 103915728511141) (lf 8855401011470265925660) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 7305703361494888349704) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11812323468) (lf 11678277678) (lf 1071975470382039088) (lf 11812323468)) (node (lf 1466419) (lf 7084333445201925619756) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 792718756500865044) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1062968268711362572) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 8855148807692109463576) (lf 1153052355081388112) (lf 963853893275631750)) (node (lf 499763) (lf 7896125293534955274286) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 1153059504323035172) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 127553416003606) (lf 3482023) (lf 3482023))) (node (node (lf 3557138469) (lf 7822131141761518780444) (lf 3557138469) (lf 3557138469)) (node (lf 106115557171377) (lf 1008923970718318646) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 107764488110136) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 135253218738246) (lf 1597579)) (node (lf 1035923583015338118) (lf 7895990175650529263644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 116561118134336) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 6051171642093026263048) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 963853888912908312) (lf 9076590809066900946982) (lf 11610988683)) (node (lf 61026049810447) (lf 7527055295275178770462) (lf 61026049810447) (lf 61026049810447)) (node (lf 13624729743) (lf 882790748243132424) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913489) (lf 118756383260680) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509573) (lf 12886237248) (lf 118759604486200) (lf 46731190509573)) (node (lf 101716973740181) (lf 1080958476085542956) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509781) (lf 16845766704) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248985305) (lf 9445525677347623534606) (lf 17248985305) (lf 17248985305))) (node (node (lf 119309428007061) (lf 7084360455804573614104) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056371) (lf 7822284277342989189172) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 972878684648570902) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 135255500439656) (lf 11074117765)) (node (lf 7046733833) (lf 918820090991263772) (lf 7046733833) (lf 7046733833)) (node (lf 14430036103) (lf 1080980466318344264) (lf 14430036103) (lf 14430036103)) (node (lf 7584161865) (lf 91268592222216) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603750411) (lf 774708756708950046) (lf 1044953871946678310) (lf 25840603750411)) (node (lf 7010555477762724118670) (lf 86869874753566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271053890756680) (lf 738675560435449868) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107185) (lf 107761535320076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 14362001443) (lf 1062957271447371844) (lf 117110136348821)) (node (lf 65424767508519) (lf 116559775957036) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 15570526312) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 14496727060) (lf 2056435) (lf 2056435))) (node (node (lf 10478164980977407000588) (lf 8855301930079440338968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 8855392017465150701620) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 1130534360165761072) (lf 942181) (lf 942181)) (node (lf 3391789) (lf 11006509092) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 26941055131661) (lf 10469572636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1080976069211586636) (lf 1663051) (lf 1663051)) (node (lf 13429734148748914294828) (lf 8560027915313891016712) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11745222795) (lf 94562832187427) (lf 8560172052492199690288) (lf 11745222795)) (node (lf 7583834161) (lf 116558836432926) (lf 7583834161) (lf 7583834161)) (node (lf 119311307530437) (lf 1098963530625744908) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896947) (lf 7305703363693911605260) (lf 7986896947) (lf 7986896947))) (node (node (lf 84023517546404981246148614) (lf 6346382606463792283672) (lf 9445777909713082318918) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 864786790799114286) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 828752501791981604) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 891794095449096212) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552459926) (lf 123155503644696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 105561572507702) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 135251071254566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 8560181053094384680996) (lf 1006739467)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 9445525674049088651272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 8781695110963702595632) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 8264925065921484406828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 118757188919316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 9530114062) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 774702702415675416) (lf 1071986468182671468) (lf 13745439023113)) (node (lf 516139) (lf 116559910174766) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 1130504672680280102) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 135249997512726) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 86871887822876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 15033172022) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 16846094416) (lf 15906709733) (lf 15906709733)) (node (lf 3260741) (lf 127555697705016) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p36255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221441444e7a37e0f9a270c4e709c110962058424a5a701ac10f52d18c3610e206fc0df004902160428566a59f192c33752cd8af24a72959c19b25654aae03692aaa59712842b352c9882a01b42888442a58f15f42774431808a10c421784e7253948362c4920ca58b1b0c323485f9106217a94ec4610acd12b694e84a98952155c25652c38bf6135c376478791021e1a960c2650bee11ec95652bf833a4aca95ec6032543139495047dd91121f741c352bb8bfe192c35d86728b7716ec21c52b9826202ea8e8c1ef23a14ade29481a689eb064403e44f189e2153427a52b587720a1a959c03700f94ac62bf81c8a55315742ab85128ff71fec441805b2551122e209848aa55f118425552ad8c92196a8ccc64923314aae314920290030acc900448b8082123421744878916121c2b3461f8c3e10e23b8c771100148e691c8076a553201492152a188264a82953c0d901f14a963ce87a8a547128c07c5239a4721fea950c04508614a7e315821ca53b0ad4900529b8db61c0a94cc009003218342718430a52f13940a15295a3a62012918c80b24621902949c55709214a462f08690a463210c42e451b882a48c228cc5190aaa146a947c523251b131c28b528b8c1a138c91951af882646ba310c62109f210ea944c197250f017c03e47b58c66018c221478b90f61e2a2f3c5e70bb61ed2942c00d001205c23c8c00902e50cde434879086670cdc1c58332a50706c439e858907b21d248cf81d4a50315dc2c985b0a3a301bc8e8527f82d2166c28b527d826615fc277527b8b2a16d293ccba724ef0eac1d68b1282f33ff40c28f3e82eb05e400a8174a4eb49d493b8fc304763ffa93bc23f048e3ee293ace4d1c8608f471e52739c4a394418b8e3ca4e307b401f8204a4df0f2c2c59214a4db0d9c1ac8363135149ae23084a6a4d3040c0a04679803602948d946758cf2174433a47c190de1f023e2c7f70f890836308820c89c313842b340dd81ba0092933c10302e549962e785d10d21498e3ae85b6a4c318242468678a24b44848928695224549662ac84a68f7f49643df525f8206051a92ec13f0661496e2cc8566a1df43b4877869521d54966442888aa49f04b4927421f83de18d410f52558a96495292bc5950b6249562a784a48b73104c2bb8579086516de2dc854b0b6d1f9e44983870fee1f9a929c34d24a322343ecc87f0fb1493e2bf83f083c30f7c0f041cd836a0732926c3db0d21492e2cb85b0a49307c41298024a48f0f6c1ff524581a603e2921c6230873103421c5241856e1a4243ac86910e948fe0f786310bd5141e085850709a548f62ca84a6a47718c4030821aa473220c3bf5237a456207a401c80311021df291ac05d094d20ae43f882aa467104c918c03b08611b8e2f5873f0dc6159a917c3c907d148b61d783ea8847102c2114437881a10da915c881100548a6914922b1fb208847e1522b847208b47da52299f6e3fb41138fcea44f154c2b28492a44b0174911c063094d488603784a6a43f102c2f98451084548762ca85b0a437040c0a15215a42a169290cc1b107a205540ea52178b4e48561f68485909a213c3f941df836e077a240c4810a721212909c56b0b41484627f920f8eea1eaa0a5cc2b18fe1d4c6414145828a00340a5440983da00e430783290415101e2048389080d1da6022842c8ecf001c3b48766a41b169c3a5920ba33a2112904c2e1238d1e5e43f8796a40f180c21552058c0a191a10ec1ef0439480e20a87b4a40307bc315821aa3ff15f424b51fd8df21cda8fdc4150c52110a8fcc1ef042d47de2098430a3eb104c0f68047004947ce263856689131824244842aa3e31824244843290ef15f42b347718ee221da8f7c611008e10ba8f6c84310011ed628684428ee704141d342b18ee61ed2044c1bb01110ab615882ad074d47ae2bc91e988c2124a8ecc01b02f51e9e8ec87a6a3cf19ec16251e5908a169a8f1c635043947860f7821ea3bf04240b851918af646428eec0e70589476e1e081caa3b32224422413d827a04b40124137825204dc01241cb8afe072a0f0c59d036e039c0f051cb836a472a8ebc1ef0c6e087a8eac3bb08091ffe09187ff0f1f21a43c7486190f621823e9c57909251dee3bd87d2a3a7220c3fd51d18c6e0872417c889105d473e3ce8846906b22143df4833909e20d23bac7751065473641a884f0fb5472e2c083bb0399464e2c09192a33317348cc87f8a3931fec4418858910f192c33846b790d61ada436c251058121ae443888910d51dde3bb886ca38f0ee41ff519b86d6466a8e2c1f103e60e9a8e1c251051947061138fcaa3630f1c8d851bf8fda1e76442879ca37b0eb459951bb898613fa05bc0b704020a3a8dcc3af14bd46de12883bd074d46d61df813107e146ce0e681c9077e051a8d8c2f9069946be3068430a35b46541f7485391260fa43fac77b0fe91d963b288530b9946ae44787cb90de1f2a3e3c8890f8d46a60818024a34f06dc0f051a5898e13ba8d1c7eb234322243d3519f91221ebe42787aea33b2224443519b876e0ffa8ccc88110a5465e1f69195910e22243f55193836a02e48c8c3c103991de63bc87a2839706d409981ca87e306d40e543ef87e20dd41f7518f835e15bc1d781c08b5706c42c583cb03a916a62d585350b5146361af83c707dd462e32883a10acd) (ReplayFast.packedGroup 6 0x227456788c902a2231c03f8eb8913b014c7e18fb5029e055c75c8fbb03ce249c03f90768f6b014c44e8fb51d723f1c995807f05421e2406244ad91023efc25687b51e16018442692e71e211ed62568fc111023efc3da872f095a3efc44087b526423c443018f0f04524c5c78647b5a6164a5498444ad91021ed4030884d1daa018403e8035095a03da76ac7b500c221344408fbf25ce3b523b5c76b01891ed67c48fc10e5e1ed283cc03b20ab180c21747b59f723e243da8fb5263a3efc98c93329f131ed48d94ecf8aae16d23dbc61d0c4641fa3dac8811e263efc03187b523f64c3422186151f12014c03e803b006a4154767807f20f20a8483d80c5068e1e2c3db507ba11a114483d5079a116114483c4f89a5ce3e2294ac03b00c601f2440cfc10342067494a8881263e3c4c9608fbd0e460ccc7b38f331f924ce418a8fb8a6732eb427c87171f954b060d080ef25814cde34591e0a66b0eec1f8532387ba076a98ec2291f6d4b067dc92c11f854c4e180810ca52b018c42691fb263e03bc7e18fb5045a3eda440cfbf252a22040ce8fc091034c4c440931f006a180c29791f6a36746cc7df4881a63a4c7c01a8f131f7e069c440860323ee10bc2be92410e4a13ba98ed31f006a4c7243fc87f20da414c116905ea63f3ae47df931f1f82068494a93351f764c8c23b819d1f764bac92091e90e463ccc2798fc9186b135c61a53239f82068499a9322a0ef41dc982533580c647ec4269326918f030c463876aa52b4a54999cfbd088a3eea94ac06323f63eec2288fc28ed71e2c3b54f899f1211447c2443b8062186c982929508754cc6276932f8aba124a994c5570b6148ee15a923aa63f3be498f8603264212a441e80f6a64712a403c80f710de4c9a98fd3232652066c98f532d8b2e077298fd31f1e2601e407b84a9265a21bc7da532d9f7a103402d8805265701540f38f331d723d9c07e802f00fe1d9a994d323264e018443dc87b01ed4c9e7da8fb904623f0a992c60925c113a627491aea64700ec98ec0630886173c98e532180c647ea98fc03b2626180c98ed1f70a5e3f0298dc62509514c663019317907a12a2989cfbf2626018c8d953139f7e4c4c8d9531588ca0222989c03b1e26110c3da85cf23ee4c4c0d08fc0a62714bc0d384e90e6d4c462ce81dca0e711dc21145bb8b76108a789cf1320e54c3e2ff92e98d76191a789c07b25d13c4678984451e2141de3b187f8a0e7017c974800d02ed1ede3db82129dab41dc83f845120e53b3e76a84511d9d4c363178442a6173c5c2258f12a6133c5c2288f10a0ab41642289054897f48dc25f530784be0c343b6530588ee487a981c73b0dc21ce283bc44b088a41da974d2891f814b061218fb6a563182421752418aaa157425351b39f86112c7de465790be195a8d8c09d0049462e3af84069113165c8d348858af60efc0e648838af60722440d07d0896420a43fc87f20ca08a482c487f8462090c828487da43a165497a487b895221be15a88698c62478242ad07d088a41d2427c59524d5213631b8442908748742ca92e88863104c218421780d6085a420c1b5236520fe3a0918a907b1894962483b8d364b02310c40d0c4107fe3629240838306bc0e041d38362074a0ebc1b103ad07960f281fe838706bc0e141c5835e07120dfc1af037d107e205841e8843102c21047f786ae46c20ecc1b103b107560d881d48427079c109443b881a10ea3a3c73d0e8d1d3639e874c8e931cf43a447458e7a1d123a5c73d0e951ec63fb87b08f4b1fdc3d247e3909e1f8a40dc84f10991fa6427881a8f33213c3cc47818fd21e023b7c8430edd202e421880a903321bc40c481390de204a3ddc86f0f751f4643f87d08fc322143f0476d910a1db240bc885102d1f9644487e48fab22243ea42ff90d20bfa41cc86910f9208e43d8822898b220c262478591061e123b1c8810ec5173642a85cc8a9321042a44825907a15223f2c8390a911f8e41f85488fc320ec2a444c5904a13121c3c7e5070d1f7e3f083868f9b1f8c1c3476d8fbe0e1a17fc7cd05fd001e3b680068ed71dac00347638ec6001a3b7c76f000d4a060da92b08c3f015c30f52438a3e4a022f3c06d0bcd1ed620a87b4841b07b4106523b83de48ea283c4190a0d016e02d92428ed3104c3b4520987b64822244c413091147c620991f0a40f104c903530180d60872901c06d24054bfe3159204a32306d48c8410d83720432373c73f0dcd09660f88258843307bc10c41c7836a071a0e4c1b50391073e0da81ce841707b4105420783da081a104c1ed041110b6209842c8867104c21946518e821942221c41508850c1e0f9830689a71064269420583da08120eec1b703b9078e0db81e283b706dc0ed442f882610ba215c41308554bf603591e2a59318cc96452fb80d64a7a400c06710014be603791d6a3df104c8f7421b804a177410d421783de05d406a8216a5ef058c012429180be065403e428b85160e3414852f58a9e12aa979c10f034d4bc634a8640a5df036407b52ed882a142c3da52eb8a964ba62a784a68917182424552e7807601f23d1c7a3070e213c3f252e5908e168a3dcc7e90f714b8e0ce803725b94b862308496a5bf00ec94452dd80c201f296dc55d0a394b660f7863504314b5e23084a48cf3160433c51e383de478a96ac8471053)) (q (ReplayFast.packedGroup 6 0x17aaa29c7d90fdd51462b7936ea89f05b40b78024a89b095c162544b8826105c24854498b0e162461354478b3605a40ee54458b3605a40ef54438f4e16a2a20c60d09d247dca1fc0b5039d50f60eb943b8f4e1692a0fc523283d50e68ce91a107b24ffc0eb867b017a12ba96dc59925b612ba941c6ff029a4a0aa1bc5890b162b2aa1ad13d1d4211248a95433888a114c741543188a61144758514da2863a5422b914ca85f034c21f84a8a85b19dc369542b8b2614942d844dd89861372a14c54b0a9e4f52a10c3ad059e5082844ce61211208cc82d446d8bc21bf2163c54308da136a161c2c7072a0b0aa13c59902ca14a428b542582664a029fdc3bf27f5508e06c868b05d60b12a10c24f04d94f963a793e4a83f04cc276541d8a624fd2a0dc57b236950664468748a82f02bc0e454158a624ea2a09c5930b655046267810ca81f10fc935540d8f8e1ef29f0c37127c1502e1db836b0805502603391f8a80f0b441278655012e09b2a02c24f04220a92a01d1d10951500633e93ff87b216443a553fd87b60b9c1ff53fb8262071a9fcc4b50d6d4fde3058208a7b70f6c9ed52918bb64a429fac57b24394cee127933aa6f30b449bc5251a4a21d328f3c0bd23cd4fce3ee87bd04d54fc61ed93ef86da100a9f6c37706914fae03591f8a7d3182c10353e784220a8a9f2c5310b6d4f8e2bd927aa7c30eec20153df815e472a9eec3db05d210129edc2e723354f6612782d104d94f2e2bd93caa7af118424853d58d16036425553d38a6248729d9c46927654f4633486630bd54f3e1e68748a79b0d8c91753cb8eb249ea9e4c5770a5648729e3c0d9057d4f163ad9374a7874d3427f53c185de101a9dfc3c1015a071c092812f2696153c03c802524924e4c0768088a5e7053497953bd8af216c29dac0a927694eee3a785b6a7730d8c16f83e8a76f19f43a553b5813e00929d9c0cd01114ec62ab8496a75f18248fb53ada39a0d329d5d2510e914ea63ac85b6a74f04e427753a58fb21eaa9d1c60d085d4e863188218a7330f049cc539fa33a1d2a9cec4cb02194e6e1129098a73315ec9a5539786e20ffa9c9c0ad038e4e4c1465395a7220a1a9c9c287025e4e46305820aa6c30ee41709360a71f131c28a538d887a17aa9c5c21106954e2605681c6a70f0bbc9c2c75b27070dc42035381a652125a9bfc52724394df609c8330a6f715dc296921ca6f319f435b53778cd602c4146537586da101a35bc6b70e951f3617c82110f9a4dce3e582a4a6a70f7c9a95371a33e075a9b7c11703814db61cd8288a6d70e541445369827e0fc29b3c32f23de13aa9b2c5930a4a16ca9b1c2e726c30f6c202535f8af64cd29aec7010e914d6e3ae9350a6b30be43ee5357876215c404b9355824207129a8c52b26a14d4e06a8888a6a315dc2d9534f807201f29a6c83311214d2e05681cc8f2b1e743ca5349808a4ac29a3c04304094d163028206a687081c10285cf001247829a0c57b03994cfe302933d80720822218c603086146a603291a88427135c109486980ce21a299dc7dd0f7a09b299cc03f04114cce3078206a657180c32353098c224c22982c04326094c9e2cd91a6a63f010c307832b04154c7641884faa6330104216530b8c22011c2195309808e47da284c5090a0a159a965c4e50ed113a602284e8893f127c96553058c0a4b9e193820a88c7118c32852c18c52191a94dc06f0439200e3158218855b200c10e85cf04160c7415691f8900709dc19282048c3f012c30f880300ed4a560d0807ca3671e0c04d508d80724a22845c82b104941fe307820aa0f7152c28b50778b9e0822839c3bd23853f2605884949f7b05940864fbb80c24a7a7c5c60504113e26263925a9f0b15f49704f138aaa16c2788c61104153c361dc83ff1e170e541464ed78c22082276ac27904113ade01c820497c316649574acf8b3a077a55ac131124f0efc464c58107e1126e3eb834c892b12542a7849a918f47a4230854b094921a615e8868913b00c423b85ba91031f043e6487b8b4a1f8442345bb897a208440f91d3245616ea41ec5550aba12aa41cc10d0049202642c8640900b156c2b284a68f7317fc967464f886a12a212cc5d90cdd020e327808304b11ede23687e48f6b472432046b387ba1012311c6f909d517b62bb921c895b11d490f443b8af216ba212c79d231d05862f786a90c8105462bc8490800b0014030888100fa00d4426887a818f00c498240059df23ed400288811e2612b40638f6700b620343dc862300ae05840a842138bf610920a8c9c70f6a057410982971f6d001600293211f79031e7da8f13110212b400293211f7a015c7df80ef00b6201440391d30f16031c0a88161a6220584567815517c105860ac8157156905464e384f91f961c5c7e040c79d6e01fc06282a11f1620f42f686031f0a00c483940059df248a47da8881095a054444e80ef1f7a231c029805b100e20243c58337264e10ec06180c7000a01fc10881611da613e438d8ed6887712b47df805b101220e44038823100a1edc20680531e263f0c0aa81571d724cac21d803709523eec2748fc90d6612f462184790d7e3f12359c6b31f9a1c5494d8fca918f271c27c93271f961c6c7e0489d9e263d9a3dad31112e1054625688811e263efc031930d00fa009c01d8035006e4c447b380530f6a) (q (ReplayFast.packedGroup 6 0x352611e8247192134ee655823b1ad12c363648b0c9a6b182c1428208961b18ac64341e59a7634d468a862b03ca17f63648c8683cb34d468a806103ca346c15885fd161934d60f28d230452088c69a4d3b83ca348c69f823d048634d668883171a3507960f281a11a7532f607480ed05611ece01a807c8bfb0a14a2f431780724fda0f2d225004e00ec01c8035006e51e42f085d10bb251ec12d8663197a344469485fd1a6a0c5c0f287b323da031c3238d3e862f33b42a9856106120c5c6a486fd0e4e13b2a3dd225006a51eaa3cd225006a51e4a3dccd50aca00ec2a98035092619d2a3cd225001200d4158803b0aca154c17682f10926489401b8039071e0e743378607066a0dca41dc1b9037620ea912c07d0aca156c91254778bb219c29fbc27b27ed51d63978330a8e7112421c547190de12aa8fac0bd094d336e159806710de336a6e1c59103ad336e2b2855b28e133562b2855b19b647d466a8dc3056651c697c84a49b8733548fa86c901da370a8e4c6412392031aa37c2271f7d370e6468dbd9a7e08cc68a4cd5a3ea336c66a4da19b8608ac6d04d979b7a08ac6cb546da3460faa66ac2b100d23352a35cdb5089e36aaa33c4551bb551963f683e6a5d31f043f851f5a3ea336e66d86bb0d7e0ac42b2855b25d232349108be4a5d315942ad9222a577346c69f822d1a29336e35f86bb0562019c02e8cdaa52f06e40da929697cb2f946bc82451b1d2f9611582331b692dce5b98c0f05a635e41088be4a3eb15942ad84aaa3af09046be4db9802e00643128db89c0717fc31292e89bdf1a84494483b8baa175c01242b1856220ec43480f690770ac41d0839719aa20ec8eb4d2f882a1292586cd11046a348a158c0fb1a360ac41d0838f072e154c69a91f5050e4aec69782c119aa380c2ff8b0d2642191ca1586c7080a37bc16c8b0515fe1d546a74def8aca154c4778b5f16ce51a4258849316c134be6f794671a5d4aee8fa8d1b1c06519468d8d479a2a0a646a34d2f894634ba6f7cd1b07420e3c8fa8287056215942ad92bb0bae17942558def1c054aee07d92bb28d306e40dd84130076009295dcd1b07420e3c8fa8287056215942ad85530926380c95d84aaa8cf10d48fa8d1b19aa380ca32c2b10c960e3c1d091f5050e17fc6f754638bca19da8facd35037606e48fa85650aa6124c0f680fb00720094a318cbd037606e40f68039004a47d46948477088a2492a31c4151a5d517e01c8d92a66f1a9425e4def8d7619c2210d1d30ece04542104de3850e19d26dcc5ff073a158432585eb0e4a1c643734da783da00926c4c6bb0cdd336e66d8d1b195608ac6c74d83848237326b6c5ff04b2191a6b0c5650ab612ba67cc21319f933ce11b82411abd33c633885d90c8d337e6f784491bb5336e68d8245191933562b2855b09493346325923e999705ec8e8851299870804143404f80a2013c6d591d11af132fe123823f1b464b9c6ac4cb98d8e19ba643c5ff0c8d2cd63a18c3c961b15942ad89858c4a18a425248e38bb219da2fcc1b9036e05ea158cd1b0562350a04dc07f01350ac61c783a1051a238c1588b0d191a17e401d8d290aa6159401d8499006e00e4132847b130a33c467c86b1166e08846798631266d261601d8039006e321c0da8a0b00f6261408b811916161be459a4c87836a282c1c78553073a158419a84f31616048459a45f9990e00ec01c803719a232fc11c8cd70bf21c8c66a45f9997232fc665838f0aa60e742b08cdf066a13cc2fc4c9f846e35a2586c07301f52196379833085630e841cb82b11077036416245f989ae0c5c58642b190760ac42fc886490cf162ca1e48659922518412291e10c5635a22fcc2b11076518411b823923c218ac65542b1997a154c2b288e3007612641c783a1051a20ec6a38cd100761a6c1588d6108f62be459b829919b63552158c03b04720884158847b1bbe48046c142b1844217e401b869b0c92009c0da8a0b0cb62cdc43382b100f6336c0f28985022e33ca41dcd470aa615940dd81b923ea12644718039004e0e3c1d0828d1076321c1158cc323c218ac1228cd690771a6c1328c9f08f617dc41d8af9166e219414c91ed0846336c64984531b11336e8f0862b0da5327e64f822b1b06478431582451bbd086e0f7821a99a33344a2f8cda99a309841328d6c91c70e3c1d0828d0aca154c6688db9198e378c24b8d5904ce06e40dd88e308f651946d34de3871e0e841468d9291ab098c46a4d93837206eca314cd19b260e3c1d0828d1bc615942a9849719a2330c110822d197e3e2c66b4cd1837206ec13288e319a211e48fa8d8904423efaa32c413004a175c2175463841207b42ea80249baf0f2c1f548e3837206ec47088e300493346668847908ea332a668ccd108f6375aa30d461044208dc64954619aaa08ac6484e039c0608e41168d549c0735a41108d8e9b270e3c1d0828d1bc606e40dd8d9328c200940f68e02a8c30e3c1d0828d1bc6364ca2e8e03844235b26f1c5650372154c0dd81ef004a104c2ea849928c2336c6f182091ad9378e2098de304c2238c23b8e02a8c3154c2b284130932518413188eaa8c31754209946104ca238c23d82091ac151861048cbe91ab06e40dd88d511a60092a2fc263197d51762ea8208a8b704fc0998372a8b30ca41035457812e070aa2ac6610cce) (ReplayFast.packedGroup 6 0xd74a4240e58a46131c93e40df81ca037aa43c1b9060246daa37c0e128dd50fe09d943ea90b08447e85483a84252063e087a0a8ff01ac8f0547d8b06159aa3dc12b02760092a3cd1bf07d951ce1998d6109e149761df925c93af513c0ef497593ae05744ba547187360e34197546f81b60092a35c1270049519e4d78bf702ae2ae2a30c3030dcd1dc63b88212a8bf0cbc198945980860822a2bc7770fe151061ae8fe28f331e643f9465188ce1942a13c3010049507e37b8732a77f46840eb53798b02073a761c2c126f20b1275dcec3044e3aea780d0251f7e089c7ea4ef99df63be41138f00a76f0f2c1e38ab8a74f00fc7c5537980ce08729bbd1bf07dd4dbe18183a6a6db383c19a5369874e471412a85ea9a5f105c697535d84060a2a9a5d46d24314caea3790baa64b468c1f3530f803605da978ce411f9e4b0e03091f8a53b0e14152529784020a2a91cc31d074d488609f81ce9a1f15fc687446384aa118a908c7f507d548361e080b905193b5601f8ed49ad30efc6b451ed82ba163c0ea51d78aba124276bc13909e1384e1b483ee9c1f0e6c147432186420a3a6f9c10f05ee0cc26efc6830d0e17aa6edc3bf07e1374e2cc84aa8d130ef4172820304a20a22342c6850d1217aa6e6c3d726f1370667893be913b111444e46b78e7a483229cc7530d6d0b1e29c82c68cf3002c33c4d038c1a340a6dec3d7276d33ce2308cf2997f0f7465f4db98b0e46ea406c617101936d626794269b63131ca0f4dab87664dba6d1c2f126ed131620884c485ff07ac17f4da1876a3522686c5911a1934261e98d089b3b16549574d978b2a10ea64bc52f192d360e2bc92e09afb18a499542138066084a6bcc3c1269535a62bf93688c431814105405980b218826b1c3bb0395078e2ce81e29ac3011c76b484d80de2132106c047041935661ec91a1233a35626afc3dd288935662c88d0d03aa1bfc0a685169aab15b425a85a69a9315d4a2b4d3f8aea139ca2b4d3b8b2e14b42d94d358aea0fac8df94569a2b47bc24582869a1f0fc40e68081027934361ec87489a1316349ae4d0388561604a204cf98b2246848ce81d506821d220f1c3df01ce078a67bc7550b121692679d325092533c605693fa99cf02bca124ce582aa16aa66fc5870ade169266dd21103a90d0e8ce874b0e8e15041a187dc99af0efc0e54ccb8b1e055c0ea4cc781ae03ca65fc2ed080932f605e81d699571674653c0d7234d327e2d28c9ba4161d2235bc3cd0cfa0b5c35b4c978a9615545f2c6f9274d2c361de936d065d138602284e1275d0d462c081cc869f0d441be834e901b17bc978478ba6421664301851b20f21e062be84c72539198e2be84611f1117e602f8103032205da027c1b90376013a2e3c06d0a1a17e22b2c05d19791586058866e856317fc678404f83da00fc01240279a86009c3318d5f17ca158464882b100de198c6af856119220ac45f28067009d15862b08db5047e35622b0c245193d013e6af85650ab612bc3258663073a15845f28631161a4c040278245046e37cc6738d0f1ad21034028860b19220ac466b8019001200a403f923f04160824193832904b6340c37380fd25b20a4c06287890f161e143b388070136171ca39846b23de377a027c66328d634246d58db5009e08fc30d8d590872182c648880d0562331c3c08009005201dc65f817f19ed2c365868247048a368a586cd831b69198e3318627261e2c3464882b103ca323464d8c9700ce01bc6b04c9b8e32198e5868c910562079464686631b8209041158dd31b3a36e43158ca696e70dbc0ba46638cc62c342ff8c910562002410581e5191a18ac64b8329260a18946cb83a1072e0b0431485530ac21cbc395836d09de4ebc6d08cdf0e862dca331cb0d19220ac40048f8b0bfe082c00c81ed073a158464d83290cc5329e1d0839700ce0b1410c4c9b8bfe2c3464882b10012082c00c81e5191a07b41d08397073a158464b806704320b1432585eb0de61b9a64bcc9723ae35e264bc22b045e368a331c6e70bd6198c6434c91807e34d2586c1e5161a325c64881e5046a326c3978ca6961b2c346ac8cf30e5e358a586c23b046e368c3978db08bfb51846bc8d59044a325a013cd43004e32ac58685fd1a22089468a45fd8bfe09ec36494770bf932ae0f28cd5194d324e02393f6804f350c66a81e5004e36f465340279a8632ac305827b1926516466a93f7008e010c01381e51996336c6538d0d19ca012c7078ddb19fa384ca33817f247233e2655cd5f19aa32ac7074ccb8372156c2b081b700d64bf46654cab847e3442649c1e5192632ac69d8dcc9957326c6a48caa992707949fb8c93001221bc8f64cd583ca0e3c1ce8cd51a7e182c9fb827b0086081c19887231926336c6be4c939aaa32ac6498231193535f62b28d3f27ee00242ad947099ab079466a872f1af933562b2855327ee09ec01f8047092633526bec5650ab635f466d94710ab615949108d7c99ab335433a522581b203ca8f6c55b0aca336c2554d8f808a4a5a6becd8f244a32aa3b8c771258534fe69f8d5f83ca32326aad1ed28bd34fe69f872f161a357c11d822f1aa9357e6be82251abd34fe688823f1a7d37366e6823f1abd34ee1238d3a9b1f51e46c782251ad151e6119823f1aa9517e6e682331af948966498227192147b6123822f1b1d)))) (q (q (ReplayFast.packedGroup 6 0x1c1c9e855c78afe3e22ae2c2950691419606e90650049570e267810d073e159a371c6330dc5530e3d587d92985570612783b10ed91ace1dd86b2a41b19ac90654c385f20d6ca61431b86b60c6aadfc675208e56f662d8b490caa31faaddc36526ee36aaadcc3651e6d56de1ab9324ab6b0be40ae8348ab67182c337434d86b60d32ad8c3b3022e55fc6d546e587160a32183c6e5099e0c1aab0c3d92ac14bd62a592f4aab70f34aad55af89a21b9aad6c3d30e9a1c040ac9252a4a30f4c9288352a3cf46848ce91e68e9b16343a64a6f823629baad5c35717fd56a61f691bf2b11569e1b295111b554e5e1ee9396ab4b173c34855a382b2566aac8d5910fd51fde38087f6ab430f1c1e68c00ab3f055c0c542c9a34246746e193ff017a19ec164559d8c5217aa440c311061a2204134551f876256726a4d3d9290235225acd51f16b20f4c5c6430f861e09a2a9dd53b0f3d56763cd87a10fba1f041c2830b04d1566e1e9870124a6342212ec25d070d566614395978c160aaaacac2892b2700fc3105591a342370a155c03904150a9e155837f054d563e302828aab1b194c24a4f1784763c5a947c599251d562e3358f84a8a7514c1f35589876615cc09081c0ab0f0f1c1f551e787b2479aac2c037028147b61e891eca4ff131c93f55838c4e1c22ac0c79d03813c460238f10aaff1e7c3e88318a74b05742c7834d274a0752abec2e907b610024d7c7d10f55268e4d18b9706ce26ba4d1c36106b2268aabdd57b172e0d8c5ec557b86b20d745d155798dea17aa83fc28d051200fc83f550baa163ffaabbc557092555d601f803d06591bbea5e86eba54a36822dfc6ef0b7e1baaab9c3ad04d509b61d6826caae31934257556f8012050aab6c3d319f333e43cd556b8b220f640ea556987b233e26e1c3d91b85559e1df9562aacb554c01c832caac704c499c93faaac30fac8d194bcaabf0d847b64ae382b20554571555d8cf602f41615403a8060b0aaadd2110e9555660f881ef0581555e2338f88aaab4e941a45371a7fe0f642c89370aaa70cb4a9a82088e9b1c043a6468d8d1a1a3c2f5554fa33a553c33d93feaa9f1cf41e881b1234246746e18345017a553c3ee5551824e0cc2aa7c24d058955360f1954baa1201ac15f55498afa549a1a2c3d30b2234341a281d4a6df1cfc9b75547807a00fc1995509aa120b128f9c57d23e555167268e3f044e38f2aa1c41d21b95086a10953ea87f16041df943eaa83133c2b3553f875a0fb2a9ec7ab2a771e5c0c5538d895612a4233938ca4bb1be492e55318df215fca985339aa6a4ce41965539817a54de33d8be0aa6b0cb43078330aa671bfc28e5531827e549aa97c32f0c16517a0c3c7ab0f2e061a3f4c0370285120e3f48482aa5b5204136434387ae1f1c1a1552b80ca05c2a94c24f04d1549e29091a4aa4b15f424855238f3e1e5c0c455218b3a4abaa8fc3cf07ae3002a8ed48104d1546e2948738aa3308f484c4aef87aa0f5c57755179cce395c11e8e6caa2b157c2a884eca9bf537c7218fd104663ffaa89c1ad034614a40bd5511a37e0faaa86c4c319b7163c66d47958f2a063a9cdc5732a1941960b393109cb33964832939b1cf9396672c8233047e4142a87c573075e543608c81c0aa17089c7e855098d1e087415f432387360c8c144432b877a0cac14281ceaa0f4dac20055059cfe428411290669cb339641138e64a98b0ef410094c4a9970ef410094caaa0700440118142aa0318c434854ff94fa19f451054fd8482091411590a8a9e753cc3d554fb81ba4c42a7cc4cd0e0a1bcca3054f7a7a253d632885eaa9370f642c8949b27fd3a5e2238e9690db0f6443654f38f2e0632a78c1591efd53be0ef8065234d53b61de813b0166071aa75d19d1a113bf67e78efd05423fc264ed4e9193a090c65654e9993236941238db6a9cf36946bd822f1931398e2cc84a49c470e6c1434e219cc639c270fce1f1c4208f471154e591163422a71c58f07b234240ae949aa9c3538411d822f1f69538671f82231c79537ea6f8231045e3932a6fcfd9048e38faa6ec7d50f35536e29494b4a9b308f47da54d786c23f42a6ac5290355534e02f8176a99700d4143486d84a20afc43680bd0cf6532c6e154d184062c32a67c2c5057e18c4a66c0610439467e8cf8dbca1ef43dc879869521e9532e8cf93fea993106c26d54c78b1a36f28dbc3df236d1a263348688a98b02cc143434b8f8e1f5415287430695530e0aa834ca98305340ef52218afe4882a5fd3a1296552f62c89218a97701ac96d54b9817252de2c092e0a96b4b6497c91f900d61462a59d2f9281212a2731ce63044e3ac2a58c3c706be0faaa51c1590e020d3aa50c30102060cb232fd4a317fd197633d94a08b7b197c2de865ca95f14a40b481a6a95b1be409c8332a95718b438454a9a6121252707c3bd1c1e0cb2a53c35d07cd5296335828a8cb3217c32c5421a5d25082a51c2111715528605e92aea93f05ec0d45211a422224aa4ed1d10a31526e8cf81d4a92b16743459494a93307d419954978fda0fb2a4ac0e7255d524e0f99426a3cf4ffc8f38dc2a92305a40f1548f8ca641ca9d8c54b276152362b491b4a9171d0412a83a6a9130ef410186f7065d0d0e1a182a4a5ef059c97b537981724de29cec2030dee0cca071c1632739037607180dca4fb) (ReplayFast.packedGroup 6 0x59ee88884492239594637b9650a8c35184a7b5099a13210b2b28c2030c2553de2f5825529ed593eb279650acf3162490b5677875e485ab28ce912ca23aa273ece7d1cea111c73b56758b9e110ab39c55d0a9e13bab38c3b5038157ceaf988909937326c2d3566f8b1233dc1e6939fa73e2112b36c39307120cba760c47b1d8159ae0838142acd31b14360966790d23992b29c1ed2ca5599672c92391b6e32641198d7aa9d30f3435b4c9d993a53a2b31c5590ac61292b25c1ef2c95491e1db9246acc315bc52f565f8b3234ba910c3bf2441597603a818cacb7115489d4d35876a34d2b2cd30904f2125264ecc9d048209146e74e6da8f60fc2732ce6d1cc9595e2c485a6ac37586c7f55655875e070ab27d64f228a11248ac565383e20a22b28c4471d31593e2278455226d30462b6856b18212c161f683c9079a2c12b26c60b0ced592e20a8637109a53e42f55649992248a2b23cfe31c8208bc7e756459c823fb41198fceac87190c322871d0d8e517c0f9839b29e9590632980269f7b133c7de563f879254fab1ec63728a958ee1ec88669de7098c1308ef2ac7347bc21587690c1a0cca84ace79045e4252b1bc6010c0a0cbaa7ed4fd085958d67f58fd7045a40bab19c6c7092258c630191f6a75715ac60f435387a64eac1a9562fa34654fab16c56f0ada15ac5315099808e4262b15c3d516b90c8e1de8322ac530ed416c8d3e993f162464f54fd877e04ec02081c69cdb53f4736822d0486399a736d4fd1cda08a474455538286554a969c3bf29260cc419781ed28f50c7e2c08490810f0efc0da8069082a071c0e6831f0aa20e9c8e2808728f5351e969851291ab05349b6404f804e013c68d8d111a8e2352b13d5750175589642388510f3a1fd41f7962395822a2c6d089f0ac4302ac01254638bae518ab0fc60b26793ef61808fbcac3b30342588c1691c7173c471561b9c9608ac7eb561987960fb2b0bc56f0ada29a2a85d50b1f714da61de9368ac2b06b40d5812702f5584e2b7856b14e558465ee91ed184951ae01e946aac1f1e746d0560da05e392c1198fd6ac1718242155609806e51ac03e530f9fa208ac7214a9ba61e2a6a024c1350091545e1d783ad142550ee3d381d4a6db162ca1d81d4a4730c9491c50599e7e40d43b8900c9cbf397c9b69059044e08fca8b536d9cbe091c1189516a0b3396c11990529cbf397c82c82230476545a82cd0a9044a3a2272fd06d20b208bc72f4e6ba6da5824113823f1cd5582672e823320ad4db68418ea9044a42fa84cc3bd008201149b64e65ac0e424c84c82471cc9581eb038e7d046239cab03c233045e4342b01c3012c055816287849eac07049c086560184463edaaffc56d15b557f61d688e6abf715b460b55f99fae3ff4118902eabef0efc0da9427a38a509c1d355f585360a5c7ee55f39036169aaf8c66b297157be032805d03510d46057835095372a6c1668a8a9dc73b8c1339062abdb162c1e595dd8b4e1e9c0eb55d786ba2a62aead46d03ad55e61ea8866a9ff0f24a9f8a94a7170f3c9c5543d8ada15ac62a540d815a03eaa02c54d02194c3e16982d915094a762c583cb28794a3e2ae84ae89f7161c27d4d4980264c3a634c57f1af12ff62a686e696b3035ca2341d98b1e05740ec4b478de255e256bc461016247fa55ccda1237e54fa3dfd3d90f7e36f2185c3c90b221d4c39e82dd0756093c6de888b112620d4ae087f52ae60c2c1f44aa1812e19546a44a9186b22ffa522c3d51995277616689dc93472f2464189a307762d1c52289a30776329c9ef936316b22ae454882db15412ae65c581b117fe2bac5a44aa195222a8455c8ad703ee0ec4507824f0caa5032575c3d305b60ec439e95d6948b1cf44d183bb194e4f7c575936303620f645c48bfd05f229145a3c0ad05da071c8ea8395050e29f6146804327212916aee8b4707620b3412795bd27e52886a5e87ad0f9619f416a8211253a579a4d1c9a31791283e16d867d2809277612782a49347320c53f89dd2706329c4d18bff13be061c57649dd9906329c16582ed05ce2d644fd873d13ba29145078a2129fe0ec4aea49dd85ce2e2c65382cb05da0b9c4ee89fb16b22d2433e83b30e7a093c3e68bfe93bb2d644fd8c8114fa2bac5a38b8917fa1cf41d98591049e0d6417c81872b821f744ee87a90fae1e6c8f681d52716562463a814d0dfe4a3c63455eb9ac24fa49388494a81b503413549af83ee2d220c3c2f9022e26bcaf38225030d55fe090957f2b1126be17c83b3022e52f44d78318abcf0f640aa95e6abd30d542034ca78b3a0f7465355e7aaaa52f2236c60708da19baaf2c2f92b81519e9389347038d25d64ba9466a9870f44a614db18afe36c2571c57f03991a7634e916c92eb2b8c4ba55e381663c8e09781c69e2f088c7df4e1f9c3e091c78b4f0f9e1e3c8c11f8e1e83cb079414753a587a24e929aac3b30ae64d524fdc1af036227eaae6c581025e5732429c8531a114df637c937caa3f0574acd49d78b36275a440c1af2a3e22040e2537987824de2af0c36318551d361e9874c94df045c53755df86b25212aeec1f7168d576e0fb8fcc830f0f4c2c88155030e0752aecc1f71f6d575e33e95d5849e1f32ae9c2a1214157460218286ab9f16646ac55cd816a0722ae5c1e115d956aead58bc880e310fc03855c98e0a)) (q (ReplayFast.packedGroup 6 0x31742d78c7f2c871d54642563d88ea447a585c6030bfe191430287190e1a1c5c3888b0aaa0f3efc8b2916b21d2088c34b90b72476459a72ecc490ea2313a585cb0b2a0e2cccb0a964b17612c2e5858e5cac1b12dc2598c5a96172c2cb0a85b722d212dc4d151699f7e3a7c11d911e9617541c2db84072c2a03bc24a960d096e3efc8b2913b223e45a4777831308f6099c585560d96922f2462d81f7259312cc7df4e5daa0e16dc5a58c7f259231bcb1e8c5d09623974b218fbf2c1a07dc5e54e5d8b6e31fc9648c6f2c7a31742589507169639744f180751d3d4b26a838b4b2c9239744f180751d0e0d9cb0a8bca9cbb58540d58bcb259207dc83e8e5d089241d2b24d50716965924b068bcb2c9707dc7e0564993c6101c07784952c2a31745e5841d06ce443ab21c4f1006e01f400a840701de58540a08ae387762b8ab1fc3b72cda1002730d63f1cc23a2c1118e6eac7f58fc11d822f20b558fe83782252155326e2c48c9aac7b15f4275855d2a4958ce2be84eaaa0f0bb4a8351799f7e45e41899126ac4f421c11d912aaadf0054ab755078772541ab0ac3b72cda100ab06d66d2815575e0df9293a39e168a2d7c579252616baad7c5550b65275e1ee89d6ab2305541e8936ca34b15dc28f91a4aa8f14c493152a59b564a9466554f585f2568aa68d59107dd52ce16e953ea8c30b741f45451890a16a2a1cc35707d14e7e0fb8fbe8fcf1cf412787e71b79437e1d981c09e1f019c9004e1fa9ea12a2565ce1f1e1d081e1eb8c9e810f437c22a844f21b1020e10282070012173c10e404f8106013c56583fd0d9a0bac362872d010e03ac1df92f507e20c9ca598e6a810f0efc07981cd01ae49541f08086a7271fd41f74acb809e1cac3968acb0d164e84b064acb809e1cac39080830da603ec05680a7013a02bc648946301f2034c5654679836a19e2987c3af261d07661e881d881c704a40714d3b8aee34ea65fc3b9197d4aee1d99450a48b0c14ad743a18742009c329838f0519108620584208f9b0f3c3e650598b2250e26d3c3c1272516ee22285ba9a7f0ed469f4acbac4a0efca3d94930669020e041875b05e203ec0278acb01ae03641f090590d8221a46d35059809e1d6c04182f11596036406b83e101f61caca598da695972b2c041c0830d8a0baca59804f0e5a1c5439086cd20b1020e97e80829b270f4c5a94325875e5a4a041c0fb009e03e406c872b28125924027875b01f20364a0483e10e56033406980fb0da6020c91483251b25369e91492bb2c8a09cc91c8c8f048a35026c9c31d1ac200fc6c983a7017615449eb404f809e0bc4922804f05e2369c36086870d165a5a97ec0d701f1369e02782f11b4e1ca4a30864301b2034c8f0961a9b4f013c17880fb0da60a1493a4acb85e203e2300c60129a1013e02786c50d82599c07c46618b124e7c2d2404f809e1b34a6f804f0cc20baca044661809e0bac25492f92d1919461e683c9078e2d72027c0f9019a034c07d8da7082a013c1df80a7015e4b4ca49871d0da6575c99c404f81f2033406980d901f6369c565804f0d8e585405d86610cce592c732404f882a1b4c322871d0c864804aa392fd088602ec027820928be53e4a3883330722194433185eb0042050a95cc59d01ae4aba6d3c0fb1b4e1b1c95c56258baa178c33b5615807e49d26d3cda701f612a406980d90da6191438e92012a8e08247f594e11c8608dc7dc55d7a8c651ecb13549f882a07bcb1e4ea99d2211447544da79b4e1b1c07d92b9992249d26d3c7290da52c161da81c295970dbc582966915952c1656586c501f12b2e1b792b90d9a0bac1788b0501a6033456581ad026a049c10d81ad024e04d46d34acba5722c1407593fb01ae0bc417586cd0d960b2c1b7875b0e9e14bc2948acb25c2125492a8d6125f2397a565d61315952c1695c82eb0d9a12a497c836f29bd2b2eb4885a5108a21448d0919d0fea527cb128acb2bae545cb1f8b04a93f5844a8b926ea61f0ed459752b9a572527c9874acb95862acc6848acaa93f02c4335945d892a0a2c56b9308a61f4ae41b796150d8e1ca4322965f01ae034ca2e864301b2034c8f086450d8e1664a7c8d2f2c860e3432885eb03da53849878fe2a8bb1c74394846106de47eca4f925528ba58cab2fd2f5107a03d49eb8be5015647dab0ac0f901b20dbcb4d52b9a5725a74b5086c728c2033406980d7077a594c1b780fb035a597cb0a56a1ad3a4ae41b780f901b2034c06680fb035a02a4093821b1cc95a7e09a820106595a761b7872901f20364b4dd4091cc95a662948442a5730dbc95c86c711c603e406c80d32d2f478473254ad86de52b2b4ac013001202ea95cc36f0da61ca438e80fb01f206b404095472571527e0068135293d517609c8c972ce612926d3ce5f28ba06b472f81351b4d5a4ea8881c29f7b049c7de565facbe51aab48c5890b16161c574568fa612397ab46c6cd29bd5a2e1e58ccaa45b0f2c9165685909a12a2a30c3bd0d8e5a1441e9653082a18a432287110e3a5182b44c3e1074d5a1e2ac856309555a1636084a8ad07166428a528f8aaa4a3ab40c06d088559fea1d85a6acfb18dc2f552fd83e64bf2a7acdd308854bf61cd830329e941661848e6b204640bc7259035206e0c9c6b084570db64162872d2fd0a253a0e74084471d05437e86f844921c9) (q (ReplayFast.packedGroup 6 0x10d400d85630ab2333491f889d1c2a36442fb87fb8ff6371244ec05900362272666c0590d26215c42e8b0b0036182c21b889d1b6e333467488691b21333602c8b0b0aa2157c1158229195a373c20485f11c3213cc68284d718a9227630d85f32391215e02b889c85731d04ad94059961610d43a080591bc2181415c8d3d1bc90ae602c8de11bb210d43a085630ab2215c34986990d62379c6d486250d220ae4253485790ae217621a966290af202c32980591bc218146ec8b0b0e820e8c39f839103da18942f580110412215c666828d08f21b0c498485780b2378430288691b0a3b546d4822b01d23282405c435042f158c92c40599bb22c2c00d861b00b2338c973880b10ba085c6d4843702c2379221bc7410c1609ec33b42178036090c12286b51b8e32842048de90c81016630d8dd9003651d46d48243048a08b435a8dc71942361402e840923c637a46f5864110ae48ac21b805909ee342c6ee8197042d51d621a80ed194208cc6c288692cc54b9e02b92d0a47f21a425352318c4a598a6ffd23f2cc537c61c88551064e066c0a280ef03993716018969c9a7b19bc35d966286530ca4a8a86fc991f37a430d923090e31d0415a95008be3010c97345c9a9ce1cac6e2401b8be2006c788930910e24af469e401b803617246988c8f089234b2585c5630aa2124c648849090e30e442a8839f0abe1be4a3a84ee8be335042e4801b1a62113c647401b803601742ac85c90ac6129a2e5c5f123dd006e01c85c900fa006c20985d504160e441cf85cb2d265abc3918df51bc21114700401b807201f41c8839f003621c45858f10803700e46f8801b00fa17241c8839f03da172c95f81a11bfe4ed499c82049bff00e403e85c90ac60e8c6f885cb0342022407680cb281237fc69684451a6137fe6d78dc90452362a6f8c039073e157c0f68025196621c601c807d0b9215442af85cb1e222f9498445cb9bba37c42228dfe8b930e8c2b18551073e157c0f684150b96172401c80632d5221c418b80ef01da125c04491ef004a5a6c659d289257e0432438d6ad1a5a172c2e496a90072018c03e8391073e07b43088f112cfa2c2c4388d8c96174a2cb574871846208b46d281a11b65172eb5696a70b9637848f785f10ecb5a9c0f686112cfa1bb66c8822b1b6d17c62b1855119262c2c24b45cbad5a115c1198dd903da1844b3e8d8a8b935ab4b538cad19423c4498485c90be21be465945c9ad5a3284b46862f196207b4308967d192a4c2426a91ef08d63c441848d6104b65a9c65687650b92172c652869f1952138c65986ed10e6218432d96b28ecb07b4b568ca10c2259f464a968d0c5e32c42ac84150aa21d042b183a50dc632d4b538cad03ce4c2426a968d0c2a3c441848ca909c632cc36d86ed10e21d9432496b3995e08b46498c98ad6332541168c98ad5f4afc0d08330ad5b5aa4228845508363294b4d803900c601f40d091d12d5737241188d8aad533504b53c1ed0c0a5672b52c02d095959f63a0873f082a59f2b51c47518b95a8635a8ca4ab3b1d0439f84152b395a7623d8422ad3737742288dfead2f1c1c2895693ad26112c2288dd4ad2737b42238dd8ad1b1d0439f81ed082618442f54de98be617c46f44ed384c63b4aabec75b06da55f2b34c3bb038d000622284750bee10e40008422accf18943608646a65f15f499784f2ac7b551411f82331f69589e08c953b273558361dc82ef0809541e33e86b6a5930f2c2c59216a2f3165c1ee81dea2d3055490c835b2a7921de230887689eb017c01b84f4a25719ac56b4ee584464282756c7170e2240e2585c2791ac11c3613c93a68d5f1c4438c90068b5f1abc75696672c7a2c2c30185ff0c0a1c6438b871122d212dc2598c2b0b5e305a357c6af0c0617fc38680ef09291c367568b0b182e58f4b3384b31d5a1abc38682cb0bfe181438b87112a0d2c3632a90268e1b599cb1e8b0b0c0617fc38c80ef0e1a125460b470d8966448c886847b01de3b92357cead2cce58f458585ff0c0a1c6438687112256583416d8b2f161a0a2c5d380b1182e12cc8bc86af224544ae75696672c7a2c2c2ff860522560b6c11a8b2f051602c49648c16a2571c4438b85ff2c7a43ec87a86ad21d13ab6b1e85ff0e321c4416f912b1d5a589cb06835d1641589e756963d0bfe181438c870d0e222c3416f960d06c60d745cd560da1ae434c35690cc9d5b44acb33963d0c0617fc30287190e2e1c44b34960d2d1a5a4cb1382e31d5a4be47304ead9d5a1ab48b4569386ba2ffc2d78bed096645a2b46c7571d59583638887170e3218142ff86032c7a599c89596691f9203bcb0685b72d1a0d745ff82df096e541ab46d68d18b612cc886847b1dc95a3625b8757224d5386a708fb91fa208947215627a236443c2248e869d5b589c7565669acd216dc5a4560d81de16dc24a960d204d21d643a85bea257181438b8fc12c7a0b7cb3386030bfe191438c87170e2244ac11d968d23023ab487d825b01de16dc24a96692b795a3638887170e3217fcb1e82df225608ec3028e4b2a0e1ab4818512ba25644a4356911eacd312dc3ab916aaccf2c2c60687110e2e1c64b1e96670ea6313ab33d12b06ba2f8ab2fc36307d151e6a3c918eac931d545e6563d8e221c5c38c86450bfe180c5858c2f2c7a0d74601563d985e44ac894910f2c7a) (ReplayFast.packedGroup 6 0x16e000968d1bee37d4649862b1b5a08ac6c3403f8062000400d8003007e37dc6498216807f00042e580011e2200c40f686112cfa18ec01f40318002006c001861103da32bc6518c932d4e107a00dc161086a1d0400084130e7e18446ff80012d1a006c0188c992d421a946568625196100c600d805b0d6a1a94159800100625a3202dc01b00025a34788805b007e36da02dc6251b7e1a8c2e4401b8002006c21b8d7b00b6201c41185bb097910de000968d086e12ec21c80318c4a00c221cc05100025a3430a801b0456366421c880710464cdc2ddc46b23dd12ee21a9231195910de31d80011e2200fcb58441f993232b4b3e85c28653358405891ee857318b4b3142b39b7e08ac6cc41618b96000202bc5f109dd00fe03983a3074a0e6464e82452cc9000e32980011ac2158c2a891ef0162125a000c32923a2000419496a700061bb41198d18806308ac6c8400380060ca4b538001007e006c0188de11b2200b42fb847508461ff4411822f1b9e12ec25e859f0d261ab470d83fd0ec100c6000803104663612018c03f0006000400d96a523a6216411982471afe058430c8d9f0e363632001c3292d4e00045858563000610dc70a82331b2a4be431b806f10de0acc70f400380060ca4b53800103da36dc6dd82330c1659f46bd400386525a9c20a800116161cfc0f68245045638546c882b900ae18dc9e84001807e2c2c000801b03da00c430296a71baa000c6fb84752cc61d0439f8625124a17aa001c0012d4e3754302803f1616006c3a0873f03da324415c8003199e1b1c6fc84771bfa24942f58627166a37ea018c0011a6200c420f85ba8b8708b464a441f8b86351420a8b0b0e821cfc0f6860b086e59f42f5862f083d170e58581ed0b86379430584372cfa36a41168d848b87006c30b803f0d3e17cc320885923a6031c58581ed1a8a324430584372cfa33122ddc031082a00fc585801b0e820e8c39f839903da38546f08c910c1610dc66c967d0bd636dc23b8d910c5e385c160829916dd00c62dd85c31a8234b48e880308b8b0accb434031807e11d401c84151616006c3a0873f03da00c420f862f0bd6183c2e28d8d1b36018c2a8855f257e33d42798c348b8b018c11682311b4a4a546d9441f9b3208b46df4031807e11d435485ef1a321874118803f003600c43da921e8063006c01980310b8a1ed400d841f09aa372c6f88d008b8b018c95f80ef1975170e01f801b195a328435484750b86058442d88230979170e656861d0c32325465a806f23c516ee01f801b0b8632b465086170b76326432b8c890b8a031a32bc67b01d65a1a2ddc03f0b86328423a86990cf6194c2dd45c39a5a170c32b803e8b8b474c2e2465788ea17bc34c86490036203432b88588b8b21640b045c38ca600fc34c8de108ea170c6db8063007210541d1839f0abe07b47088cb3004a03bc9d945c38cf616ee585801b05961b4c61c4329800234c210bc2451b5901661168d18807f00040f68b0b1bda5a9c700803f1c0a182c21b967d1b5e08b46c5403f807e096c6ec80011bda5a9c70085f30036170c10b8dc9000237b4b5380591c01085e0008ded042e47446c54217800237b4b538e01042e382401f825b1bb217cc00d83290b9e16ec2e1ce070c921a54406865910b116eeb538e010be6006c2dd885923a637146698279045a36ba2ddc61d0e82190434986ab0d220b8c6d74329ad4e380430e81e70be6102c20a801b0e82158c39f83a50ab215440f686e30be217ac7058cfb0c5e1b6c10991991c0d085e0008ded2d4e380439f81ed0c1e4c7cb3e96ab0e4e0ca201fcb0b003600fc66980571c0a376423d8c3a80b3090c12382311b5e329491d8d8a80af1d04b26403f800237b4b538e011bb2006c648803f24e2381410483090c1e382402b832719f61dc402c86db0d4e382c38a8e0c80af00046f696a700ae380202cc5f304261dc48e985c51011015e6e48247048632940778dae800334e402c8b0b086a006c3a085630e7e15640f6885d0002181431285eb00223e2c00180570d22031606c84a680af0e8c1c886c3051a015c23a892480af1b0c6dd880b10d2365411580e9195d000e3a08d8880030164000847508ee000c70a8c9119b1000e001885d00b2000423b8ce08007217402c800108ea11dc00186931616006c21b8e1519ba3b54075860f19d6323c9734003961610d42b185590572385466e8ccd19c1000642e80591616000415c80031c2a015c6db86b118b9015e15c8e150bee006c4388d91101603ac3fd8cd880070004585801b18722174000800310e22c2c15c84350ac615643548d95046632bc07684a680072c2c00082b910ba016421a801b042e21a466480c70ff21ff4915882300b612f43548d9480032174585889d0002324421b8cd91a0a332465b4001913a1a4c42e80590036322c3628ce31c2a36dc66c800119d221a46c8822b01d232b2000c5f700ae12f42dd8821103e000c42f91d324561e1c00080c50b860b3432d4ce390ba322c362889d19c310d42b18559094e33264348cc5199235ec12280e919293326119822d01d23262662ccc9045a3312645c89d10ba10d42b185590db248fc6718d05191603ac662823301da3222645cce1196e08cc0778c8a9a0b10d42b1855923e9338e21a85630ab23364666c0eb094d2276349885d00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4b1d421b966a007e2f185d50cee0c7c4a5801f0c32031410d46199262208200fc0c50bba175400f96250c8e086e3ad8618803f178c2ea8677196e031420a841322aa45cc89f916d088e007c49b8def21d9007e2ea80230032004400f82e7043608249954cb78ca6031465b8d050eb61b5265bc2f31a092dbe133826121d924f632a8dcc926f03142f185d5285923ae0008d668c4f0e8c67a461985e61b5218fc619018b0c7c4a580c50eb2165418f894b0c4e201e2bd85b48c4f0c7c4a588070af2031431386bd24f5229e0008286900f23ac18f894b100e14aca818413117624dc453893d16de24ba650d05320be08ac72d4911a126089c86848eb863e252c298880690b7130c08c82c70fc90c7e21b831f12b6162442d88eb1942229c46885a3108a468490c891092471d6c0b048eb818a0c7c65088eb1a621d3c65148eb886e33aa45ec75529d1216e18f885b126d22ae1b586ec8bef4c94b4545cba0ce1246847822d20b90c7e59a80c5063e34c43a784910032004420b8413125e19644ad88bb0b1215bc65188a700fa01d42e585a31d1e1aec39188472a4a1254752879d127a022c26b81be863f12440628417082617dc65b8581063e124c35e86bf21e245c411c8c911f7d17de248867b12b622ec2b786b707a62442248c417082617dc248831f092a23ac7e48923117a19ec20a843725d622ac697c0bd26e1248e04585690cf610dc697463381aa18ca475c95b082617dc7e4874f092a022c20b831f018a19ec49182f3117610dc4754d3192b6248e3aa89228bef031435d85f7125d23ae2b78d2f12b623ac4688755076a248c0e193830f36229c8d094bd122134be4ad88d127fe222c475879d160934b623b84751d892dbe08c8b6e9a170f2ca594d0592a223ac32a893699f7402c760902699d319c424840c5818a17742f186910baa105420b841301b24bac2498491016219c2073c75119d103162ee85e30d22105420b80e70b2a031267ac0010511039e4a58ca10ce617742f1869101ce33ae33d88d112b633a61ec8660926312dc258893099c750c48a64ce1821e022c0df4aa1876a2a82073c415082e167407384a699bb0eec9fe872b26c533661dd83fe99a706147974c998ade3262667d68b2346375a666c5f7082a104c8059017088e4092664c3af2c4d33162b783af259132ee94995888c1f104c30790148b97105420985cb286a111c2278e8e8b97105420991350b96454a65bc41708261aec18f4795a73604643ca48199032212a3d3c7a72d1532d616c953e996712141f54cb1ac1e211a656c79d273532960908f3e99470bcc9c14ca18ada24da64ec11b22d132662d191cf25751e9e3d385a28833104c20c857d09e532561ea92a499270564b134c8f86c207dc17c95b099171be42978ed6991302b407b4c3983ee0b6482f4c3580ea063a5b7c41d1e7121a6434967b1d112cd620b84130b0202bc2494b0b85e64f12494c0af2441249620e900a913b1604a0b48699d06113c22a910a90bf1124726485da37e070242dc4b1125d21561ee93ee8c1f1054810860f088e4102411cda1239e16a2410c925096a24a240fc3d70cc1203672a82251fc1202e08c95d6901315e490e48078cb224ba3ffc239044242fa204c40921c51ff61ee93268ff7439c83082671dbd1ed61ca83fe8ee30bcc9c246ed85e6101a36dcff707ca3f922d9c5970af616ca32cc6590bba175420a8019002201f4376820b0db60dbc3b8911b043a08a485a47718022006432c807d0dda1b6c2ea820b0bba0dbc3b88445223e087411490b68ee3177400c8413221e087411490b08db7105420987710db644dc8ac878788a245423b8c0110baa1bb410485dd082a104c32382f10ee2438a376c4152032104c36d85d50bba191c37686590bba006420b84130ee203b43618e1e8ee343a422290dc8ecb111c80646ed8032177420a84130dda111442a8221043a42c2376c5dd00323efc110821d216d1b8e1308ef68dc308e483a46db8db644ec22391628db7112c22291448d4f4b5426d467392a2252c3a8895a8cb3105420986591d223a642228e9e8cb310542098659089a114c89b4659882a104c89d844922a1195e2c583d12cfd18ce1ef91a68c4f15e4a2546198b2a34ba30ac5950acd183e8168729204517de20a84130bee4024225900e8bef1114228901a8bb310542099015088a40822e5c4551d2d17260f481eb0ed9170e17290728b770edcabe4437882a105c2ce84368abf1e7c41584da897b0edc20244bb879a0faa21cc479202110de06b84a6883f1b843844409a1f213e47cb40c7818e11443da43158b9e176433942b980c24aca159c4d704260c543ff42179f823fac11b8e4a82c30eec9ee405b810e39f202bc5f71b8900fe29784f0806315dc2d8401b8c9656943374001800234e2001cf110df24c22000c0011e2235840238391073e000c018801b251613948f785cb0662068403e805d016203da00dc0012d1a006c31982b8803700fc018801b0c7600048fe8f10807f00c400180010c2215442af840900ad00c600086112466000a00dc0032d5200047888047261200c42b18559007e04e400d403f87220e7c37c83308063000498491ef00065aa430880470ac615642af84090be24b1c0d0801ba46a01f2001c0030002006c018803f00b65a9c3b28c931c29) (ReplayFast.packedGroup 6 0x39ce03a8e269c83415c11690828b9707bc0f685ca9c7f39cc112909299d307bc007801719d238fc7e78e1b044a0dc403e8e409c7f07bc0078017044208d411b8e3f1fa20dc403e4ce983da07bc91485e5001e005c7da8fc51f6e08ac6748e3d270601f27c6c1f103e60ee4b299641074d39f60f781ed29c207b40f790650e5e3f040f781ed20ca1cbc7eb82251c9539462bc927a8dfb051c3ae93e3028e3e3449586fd114524ae3ae89018a5616da37ec021001e05042eb85e90dfa24ac2eb800f002e01d403e91f7120138963979064828f051c9e48f8d120a228c45b81171cfa24e20a3cf8d001e00849fa852b028e227449989051f1a228c2eb800f086624e408d8f39083a24aa480c1ed1c8a38949398e5109ae2402797cf2f12ad42a60f781ed20c9427e2ef85d70c8d41ce2bc9380a0cb58f4aa28fd9044a3f0a830c8091265245ea0a85310bbe175c00786472a8e246c489863f0b2a20240188915085e245c259841d22793e364828531001e008490e85770af624e40a48ca5116d3cde2c993bc9e5f1d4c4a64f1f8e024e9277bc701069939f645188b7120a56243cf87971cfa30d44954eeb8b1e055c6f3418786ce061a76fc35906c6242276bc76d28c93b0e1d995a69d83003c01081f303da0cbc19686f902853a963a785c49c37386c73642c985921faa74bce831f8a09847f74e8384ce09947db4e7d914624141b2891e9cdb07bc0f68e439f723f441108fe29c3707bc0f696011f9d0d3617c834c9c33019403692ea9c2f10bcb274d5b858a55646ad4e11a8da0752706cc8b23de52b22a1c47f0a86136a705c3c9059e2ae2704c5250b6d381e0ab936c9c03035c9884dff8ec23fd26fec3df002137ee6ac87ea83a705340e94df9859e48ba6fbc59d1a1f469ca778d0e9beb161c6e44df1899e05b428b4485890a16926f7c56f19ed37b61b28de69bd71d542ec4de18eaa37824adc251057e470c4ad828690bb0ebc42e84169bd3063c3cc83ea9113107423e40118b2e222400881de9bcf0f2c6f1d53d03a937861e68c9e8507055ca86427584ea0a0c1d34ddf86820cf484f4ddd9f320cfc7c64dd98cde19c413f91e88c83186c2f984470c8112e622584b9246e4b4201ec081007a00426ead1a71b9f0e240e64dcd9ac2587c24a4dcb8c9618bc2f54dc98ad616926e3c59107b246848ce8dc30e9602f433d8d9c9b8b130c2c384fc9b830e7c1c88001065a1bf26dfc5790b6936ee2c5943b0b4536ce3ab936c8c6318c415a8218802300448d449d78022275a6d7c0111cd936b600892d29b5300449b44da5802253da6cfc0112925366e00894269b330044afb4d91802251aa6c6c0112c11362e008947a968f00445a34d89802241926c3c01125ed361600895c89aff0044a7d468d80221a326bdc0112719359e0088dde81bf004406f40dd802203726adc01128dd343e0088d0e9a8b00449e8468580221a126a0c011289d04de00881369a7b0044a2a413d802204f269cc011276934c60088dc09a4b004492445eb802217aa012c0110049347e17582c2897f112c25f92e699d700ec03184430a36198c217483980224b7c01d883891d700ec21645c591d61714675823d1a4932a61ab958691d735046a88ca90b8a1ca47dd88eb1b96088c6c64d1397722c4c32a8bca995335046a88d130e5232a2689c5c50002344c11d8d249a331c741974d0586be5582674c5ff0d8e19c22e2cce90b8a000468c82271a2533a66748d4099eb57043f648719ab6089c6bd45c599ea35442e28d1f0d8a21c22e2ccf51a3e598c2e292f8891708e41108d90874700041d18391050e122c3134cf599d233d46a0456380020e8c2b183910aa2124c6f14cf5847233ae0008d1299d31cac6a844e186ca333a0dfc119037d125e24b84e123d1334621e92da999b0e6c1c6832c8b5f16bc3234cb780220284b104ca38022029c8d84b379eda390c0bf8f36966b0b6416f8b3692b700443058cd08f2300343c8495192a2256c77784751dd5256e23c847b227525468b28ef708ee451a4a5d645129639341158fd8929709141168e3e926f0d8c16c83ee9263211405e93be925f13e480c48fb8d421162468c3ab277119ce12884ba8cb315bc67b8485082d109621288468c1f094417182c48bb30eac1b283ea89770f7c8ee44a5a53a49bc14d8660863f166c3194011863e252c4978659002212943948ccc8023004469844a58bb2183a20bc3af097510562a885590b69006605e8018818b19bc1454011802225440628011063e19ca062c415018a12a406c80bd082e12942c28ca711a2256c47d919f1b8521fe1ec87e7a886332a2eac7510ba917762c48dbc8bab0f5ca83401f9e3e574c8834019abea3bf2008c01f05de1d6c00c85dd10fe47842ea8011080e0db4105892f0fce48a2488c0ad050d22ee0aa865690ff007c06285dd07b609447614821821e0702406c3b527351f9e39786588c330f6466545e39c42089411f90c6886f20347e6441990fe106411a8239044242a220cc91104465462209c3d70fcd086e8f391e480470364161401f8046007c2f185d5082e104c67480c5082a4952011c01f063e03142ea84150046004420b892f0cb2086c17984370e9e328c36b87230e5e0824b1f81410832398c299443784360c7c4a580c50bba006420b895b117610dc2b78e1f11a2)) (q (ReplayFast.packedGroup 6 0x8a41158e530cb74a54802464988d613549fb91071f161ca431090452092096c82783090bea192434b865b10ea218a8d4c04723f641543319308a34b08ac7ef519fa2b23f7c06c8f0ea33344d4802515984423fcc07682251ca5454e0c29037257a3d1289ac72f206d447e391904c8993132443b4c3586c230d2756c7351d5a1cea6e7c1dd03b6152c6e7511b801a00240bb510980724b72883c6250c0a4b1287cc1b91a720e82873c7551381435695d91cf19bd3d6678884949dc30ebc90a4e879eb205fc7434b6f96de3b82830c2cf20c1369e6788da69ccf0b2c7334dc18e7e370213ac00104e913861d584e0837f15cc0df4855876e2152863c1b7236d107e31a841ea1330d6ca7a48bf85e222fa2eec7510bb937c62cd8df0a107112c97342ab8c0a0aaa313c3910c4d118e33284629ae300046b84d77800235da440c3b511010d2e1e9834a94430f3c51043438e7a0d0a210c03308410c2e0d8830a9af716646bd5061879250827a7d60b213136be1df8dae9b4b359c6d24edf84f65962507c3cf141d0ab600082ac97cb14bc5f24ec19ad253f2300c5ff0c013af6000923899670dbc9be4c8b8cc620140dd81b9087e32dc0128429244d246e0da89118b8a198a482c251241923b6a568d611915233665985a4917f02c4a5248a3871232aa160c8bf058223341dc82cb03e207b414380ad11460b2c1dc856107724e1c1b68ec0914723dc45b890505960ee40f7800f004215849c3875b1146050408b890d04223d3a466c2c1123e0b4c47b42c18582247c45f85c51dbd0b0645f81f103da0b2c46c82c1075e22da160c2cb12362334160895691b30f0448842c185be07bc0f682cb058234bc1c4835506ba08a411a96530832242c363905c917f07bc165805911ba0b4c469891b117e23b4afe8d2f06ba2362697cebd1bad0b060f781f105820afc33d8d2ea0af370c14d93fe9e1307bc7f081ed1f9a0a641508ff51e1203b41128e54a007051c48f4f2f9e5e247a2b0c5e50bae07c40f682870ac2594a7eec5e50bbe07bc7f081ff1fb93c1622184a89dfb0be4a8f4efb80323bf478282991df53f1e986926a9f3315d419245cb83de172c7ca90a1044e44027cac2210472431a7c7c1ef03da1cac9144e6783de07b46508221046e399a7c6cf8d00b13dee1e595b723d93b9e16b91ad28013aee1d7812128f13ae60f781ed1d763ae276fc3db05c23e3276ec3af28f13b661e68ee691fb3b7c47f835d11f93b2e0f781ed1d963b641118edc9dcf1d54b3c427f871207c40f6827f051e03bc3c048c3a0521aa481e439783de07b47ee8fc7044e40f213fc27f118617942ef81ff07320e5c2eb84a925ea03cc6758dd89a3706540d0851699f30ebc2ba81c0928319f4a4d4939a622177c00b80f30952110c007801702d201f2461c0ed0f0307bc0f690650e565382197c1f303da0ef419641479282149449c832f1282164c45b83e3001e07b400e81471d820e3c1c883bd1a3633e447387810e9e10ec49980bb28c6025c486835f1dce34fc1318ecc8f03239c67c8593075e3dec1f68ab90fda24cc3ce878111853dee16c88e69a370cbc4514cf9878e243249cc355116e0ebc48683c712720f9c16f93a9129924e61f18147065e228c4a084f7116e0ebc3f587ed23421e7446185770df2346c92588cc918724e4a8788a2865f250429383e30bca177c0f7814706de0cbca22816907be4ea434888f712ae24344a6867d20063dec19e8fdc865f25041f1814706de07b4a568527116e4ea41f1814711860f8c67c8389077a0cbc4ab894d11ce41843a98ab899f3230c1d781f303da0cb40878957119a24e4486894d0ae61d4c42e8cf903813d2617880f69e3b0cd4393832c9d8b0da4451432f83de07c416593c7065d250676289409dcb035c43e4ec586ba24324a0cec507c6051c1b785df0bd21c24802890d12821c044ab4ec58bbe17a43848021002e05dc486894112ae228c38094f09d7b1fac8d0919d1ad53a5e7cd834722113a0e3ce92ba9c4f3a5c7628e831d72098c75e4ddf8b1648626eec2cf07cd36de1d795112a1d35ae6e1955d27fd230e1e583c71185346e48688b7128248648d285351041246e0f781f107be415a477c5890e95239639e824f0cfa0d0a245c75512ad0cbe19788d311de0b74479432f865e237416b88e4865f0b3c168891a80b3122c1b6840700b20e2424581f303da0db419781ef0e3a1062438c8711a3637747ca4d1b868e377c8494871a1aa377c7cc47a383de07b48338ee521ad122e02c83dd119a255c02c83db11ee122c48681ef00b2164444583c50f52075c3d1874f270652f445147a3878a1d2c33d801889171cf40d88059078a241447395e51219007e33d801f05360a6478e43f98f464d5a02cc3f90722101424583f90e560162245c3f907220ffa02cc1ef03da01644388db680b307bc0f68059091635aa688ce2711cd17f61b683fe87f317f41fc8ce9801e005c03e43f99e9233a41fc938299d3239c67481f103e60e9c0f68d1104c6346a7a4c4070eb607b40f7909f0831389e4a68655126517f62fe8e2721053d1e1088f8e9c4f0eec1db8e272706241445b81171145389e00780212706050447381ef03da24140fb8f491e8e08ac7135083880a17f60f781f103e607b484185fd074d420e1fc81ef03da538282bc0d5057d) (q (ReplayFast.packedGroup 6 0x1afc3384397a29a338c8b884551d4d09fe05785810b3a07fe06b8dd483cb02bca5b41cd839a17942eb81ef072e1704077842103ca0bb41fd83f50ce212b49708d111a8611d48e241e58b8203bc13f81e503fd09fe0e683970b8209fc0ff443999f634b421c41ff8b8203b40e68397084203bc2f285df0bae07bc0f686710ec21bf46c18d1108ea17a40ff966d0e3e21f22f4c00f03e2005c00e8d99200509fe07685e50bbe175c2f481f304fe0b8c34887612d0e36a437e41e583e207b41c781e4884307341cb842107fa400c3b0442187fa10822e0c781072d108639693f50ec10e5e0e681ef03da427c7e69041044e3f82133c1e1194e0bd20e6c2eb11ee07340f781ed1fc23f34784822720961b0c82041cd8b8217cc17982f105d60b2c0f781ed0d8a1b2c36692f52d0e20f425485f501de4b8475c83971e023be40e685fb0c22185c30d8421054211e47da826711c1186e4698ab911e1185e1e483cb1181184617588b3115a11e421045fb91ba22bc04b8914839b177c2eb81ef001e005c01081ed036a07340e48ceb077e4afc308884109d61c842fd461183de07b40cd85fb91fa542a2fac6cd2151170665585f303da170407789390cf61b143618fdd1f9a089c82045e38bc6388482e8233211d17ce07685c183de07b421b86cd20c916fe48f875712990cf619e89468a2b255c3a8894c895b15442a991c489170534a9944759ae236541118dd0884707bc0f6821106b2414a210c1ef03da3f147ed8f03044e0a8481d86c320850cf6245891e865307bc0f68ca11cce38fa109c2eb042501765a3805c8573131c29091d10a290ace6b08245808613c2109c68b0b32036426385210586474402b938e8413131c2908599087a5a5a063c94b0e563fd472a822b1fc101762bf813d2a4d015e8e890e480971b5c32586d8808f1d649b2403381fa014c3b1402d80a601fc3b5402b8056404c019903f005a1144815402d8096394c8158033207e08fc7e582331fbe09147f9802d0d3e1aa48249045041200249fb402d80ba407c019903f048a3fcc023802b202600b42f980c70c823b1c42c805723a612b4822405d8066185c81f4057806640fc11f8c911f95011e0198047207d012e02b901f00963f7c019903f0056404c1098fcb047201747f9421380ae407c0258fdf00c200cc81f80390426196c7f94213806640fc015901300bb48ec07780ed20923b1c783902b0d3e215a02bc04b23a23f7a026c03709ea00940838516809700cc81f804b1f9600e41189005009a407c031807d034240da026c02b2026012c7e58033207e08b47f98317208a013476380570ff248ac0768328809b00cc81f80ef045a3fca025c033044e40fa019c04b1fbe00cc7e5913504464012019d0370e5e01347299037211a3dfc1098f4501fa00ac809803300ba40140c082b3223d084e0268e53206e42347bf933f00ba012c7ef9305033a401419e89ab06d208a45e882ed1fe50266155933f0c0a07b499086290c8e53e46d2405da06e0134729805d1f9600e404c901f00c618a4b4c807c813300ac80984452055017639790050096088c7ef404da3321884025cfbb1ca640ac026900500ba11d47a2802b20263eec729902b08a60134802823b1f9616fc01988010e1a3c1c763804b00fe11dc03b877f23a61e1421180990b821082026cfbb1ca64bec7bf804d0056404c22985bf08ea3d1401980770efe474c10982b88b7f3eec72984751e8a05fc97d8f7e88eb18ac23a94cd1ca511d6815802b202600b422992fb1efe01342df8fcb260a4c7c802904d030617ec03b877f23a6108c23a8477208a324476345bf8476466215cc725209901761208ff2805700ac02e903f257a40da156c603008a10ba104c24510de3fca02ec02b00ba40141048fcb047e089c72982b91fbd082630885f080bb00ac0228247047a08c47298fcb1fbe442430893090272082a015c5bf207e01747f9802b200a091c11e82311ca63f2c7ef803b0c22082417192c2808f186c2fa901e805740dc02e8ff30b7e40fc7a28d4b0c3a3f7c3248e530d2e00ac7e5804723a20ab480f806700d6113c7838f7f0c6205fc30f46978c3a3f7c81b86491ca616fc11f903e8c9300ec0d092dc8c3b16fc81f91c1008e01747f993f70c2208242df903f0466394c9198ad723dd185e8e882331fbd17d630e86171fbe4124037886e865340ac8418f0680bb16fc81f86491f96011c2fa83291e0e017432dd0370486196a2fac5f51ca50ca61948fcb0c9316fc11c903e865302f4165832901ed17d62df8245207d16fe6a58d4d0c923fcc2df901f0f16394c8d28d4d1a961e2c729806f235208dc7e545bf8c923fcc30186970c4a17d401d907923ee11ac26a8fbb1fbe08847e5933f0556191c701825b06121be43499045209a16f62df85bd10c221ca2fac5f50c9203e234bc5f50c9d19262fa86031a9635343248e530f164c5a324cf450bea40dc8158f070056192480f844d2636180c3978647200a1b0c8a9861f8c3e4122324c6290e5e4014117929b1fbd18861178fde8beb3d14324806500ba019c7bf8e531fbe05fc07e802b22b23f2c1158ff3206e002431083091f16096c9fb904525321ca498491ef220e413482784d508d641242fa869702464ab4430878c8c93467c7e58047206e4c248f784e3209a19247f9929f1fbe) (ReplayFast.packedGroup 6 0x7fa008c0110b2e1fe440ec52b006120560ae91ed241e13f2008c0110af607fea1581fe8023004413f8934901f004449a4807821e33e214ec35525e5004614e93a90022253a34bc697263907fe452894303fe233a14ec52b05391f16216842b001259d214ec011053a253a2f5d08b09b50a762f5829d0eb2102c467846b0b2e40b42da901509124c6482384791d9117ae14e874f0a6214ac467878b0ff10a762988525114a07fc4a1401192b21d4c00885910e7a0f2c0d8840b08221034207892d09660a7445c8575075e1f9434b87eb101e222c1f684590d424ffa14ec29d12b211ac00887530af616547608907285616c44a1853109c2229214ec40b125a12cc80541ff8b1e1dac907968a80230a7445c88cf0022201c29a892d096607fc9cc88e883ff078447c86550a722562008c8cf053a22e42bd8597102a20748ce87c5002223a432a83ad03fe23a404593d903c223e2008c57b0782464405183f1016617ac00888f9078a25643a9867d298e1d1c4a186ff0a4a07246f882c0900f24b4259840b081e11f423f865501164644474429d853a12cc496429d919e20c41d7840d100e25641e283df121e23e416b867d07da1fac06b8343202e3bfc97c829d1fa920c63a98958900f32ac4674801875e0d942738daa8fff1fac16f83ec8ff322e449d88a5081610442afc5730232157ca8747a3821e046c6ed89068f1b1a5c41884fc8f17165c40345038822103438085028f0b06c4208840f0a921ec40ea478180c6005a3bfcdc70fd51dae208840d02ae13f23b1c7ff1c811c361e6873d049e0eb476b46fda342467482b46c985ae1d5c662434d9b5653741a646c3841215fc0da86c28d8f08242cc857f036a148426385130d8710fc2e28f8908ce11a40074697881e10443f0468d90363722342c6b910d64ffa338c06923f510e67798b6e87ef10e41fb465b875a5182324c5890b162b82320c3ad1db118c673f822f21411886077861f84ae022230ec7011bc1186e2ca92d68c2f185c30d89650242271230dc1170236296230bca2d134204645d5405d8c9655c2007c00f00b90136007804c8c23003c6fb45fb801e43e22fac00f191500f6007803c8be7003c6e545eb801e37f2008c00f002117a60078d0e8bcb003c41c45df801e328a2ebc00f196d172e00789d68b7f003cace45b3801e36ba2b0c00f1b4914560078d90895b003c6c6443b801e362a1c8c00f168d0cf60078d88865f003c6c34329801e3612160c00f1afd0896007868c83e7003c6bd41f1801e359a06fc00f01bd037600780dc83df003c6a241ed801e1a120e6c00f28d107260078d40826f003c09b4143801e34f209ec00f027901660078d38804b003c698401d801e17aa00bc025001f07340078f8f002e003c0e6801d028601643ad83b90ac100760e68e6c802f07340e4800f0e9e005c00e8e1a802f07340f781ed0392106400785e50bae089400b80590a2a594c0588cb8802f07cc11281cd03de07b40e48419001e177c2eb81f1002e23fc48b89190582599c32389130d8e0a2446e81f71f7e12c448a84611c3e03a42df42c1839a23f419441f3844a07340f781ed0392106400781f31a3108961c481cd07223e3448f41c9801e07347c74147838e07241c480218a96077a00ec2d90581003e0e6800f080e003c1b88ce91cf9003e0f781ed001e00740108147045208d482e414783de07b483882212159008601081cd03de07b400e8419001e051c112889b065e244c1948075045208d472b4225803a00840e681ef03da1064a0a909e828f07340f781ed07ca390a010c00f123e0b6419e82c0803b247c00781cd03de07b416c82c1095a48a2007c01d001e00840a3836f0dfa0cf2010c1cd1c35003e0e6800f002e00840a1807d0651050e76282251211008600e81cd03de003c00b802103da051c19e92b31cb21cbc2f6921d0af6050a197c5df0bae003c00b8647282a01f2112c3611135051e0e681ef002e07b49599504803b172c19e8225002e008437e801d06de05c40bb85250b66400a00ec6fd044a07340f78017004207cc0f68419065a0ccc19783bf0e46051c00e843b0b2e164c0bd401d839a003c00e80bb0bf63b2a112c1ed03de073491481cd03de089439787170be508962e581cd03de07b48319097044a17a473d45f390e224322f4c5df0bae003c00b864700fa505419e45cb839a172c3d1872f21f517061d58ed88b7f07340f68e268b7321146e44515839a07c40f692b500b112b619e872f0b6d08fe844823f218a0894757423f847e089c737447587c2366a211c3bf06a1108690c91a323190fce1d58f7a839b07341f9842105e60cf2210c3f3084207321f9c3f3039a1d3c2eb800f0b7249ea1f9c1cd0e9e0fcc179842327c6400a211c3f305e60cf40e643f79a5a3afa1fac3632c510fce1fa83f3092a03bc73e43f387ea073479782e705da0fcc1db83bb07ee239c23a88f31206242c0fb842288eb24cc47b8aa1116d0fce0e6874f0bca177c0f781ed05ce0bb46888d430d22108420a927b238a4bd41f980ed1cc1108628a894687eb0fd417882ed039a17942eb84750cde16fc2bc894687eb0fd407781ef03da518c247842108eb17942eb8dd887eb17942eb847501da0fd433b44758bca175c0f781ed0ce21086364906487f7025ca418da087eb17942eb91e925ea)))) (q (q (ReplayFast.packedGroup 6 0x231617793c49033279c3a889e28c4b482c2ee44818c4a0b0a17dc015088506ce0d982fb0e190cde2b6841d0b462064240430f906a0eac1e4824f061e5702059c0b3002d07f60f08b6483f707ec0fe88b082bf057c19b800682ef01ac0bb48c18ada316245cc80918b122de1d981c28d0b19f434248b58a5a00c2459c3c12bc522c63b785cc915f290c1ac8a32874f3c4424c427784de09dc1d348ad825e02ccb3448a98caa4182452c10d002d21067e38d9c806721048fb4011802200ca016c0110059001e00880068b9b00442e6476f80221dba3b3c0110ecd228e26f887687ef0fdc67d489f822e04645de489b8a56365a44bd2f524f51a2637986f703e10b9639f822483db4c643b4888281c30b9448240db85ca09441e083df036e1a249b794c503da0b146ad80e101b6521c2a885b282ef521c0bb48958ade29e243dc35f269521d60aa8dba90e71d4463c486ba81247e4035932290c71ea43d5876d0fb25712430c21106ba0b4c8494859a9864862420c00d09a520e63ae8e5090630f3416b91971b79205616b83c9242d0d161ec873d036246848ce83450fb90ace102933305651ff6a338fb68ff321146aa41618ebe05823d1ccb11aa91526170841186da491a207c57507b23e64ab69654870f177c79143818afa175c2149330802325644188589070200442b78411081e1cf40d7887a870325644188381127620e43a78751129e1dc42a487a5002206bc2078411106215bc39e85890fc6229495d8907076e0db437c85bb11f20f5c9e088e9076a093c0e08df3070d0e0600888310ade06bc208840f12b21cf42c487e5104e1e8c452811907011e8e41889590ea2253c3b888388a930044418856f035e1044207873d0b1215223c2c7070e0a0072353c08b0ca64b822f4c4c72b9d172e1d7815d0b1e3842206c5230afa1fe2205c4b10b4d02d605280b5002d0e0e36386c325065a0a1bcc8a303950b060988fbd27f6177c0b58079034902060409447025e049406e40858b36131c2bf81b503ba469c6ea81c9073202120a3c3c1271102060b49445288e051c1c98389019e0fc4a0285de802300444a182c1114a22e41bc83bb12b220c42c4873d0102233c0d8840b126a16041f8890f021e45a41c189072a6224ea205c95907b20b0445288310b121cf42b6878502aa243a040c40b0b360f7404085e90ffa077c087893b007a0e0c8e587691a4d0de616089591062162445c8921114a1d5420689350ada0de41af890e881b1d542c4840d123624ea206c5810f4610321c0c40b082215ac26d42c1906225641608751070224843b8894e85830e044ac8831117200444a185cb025e049435388cf02d20b02353c5cb0266043c2c4873d03620e0c49d45cb8b121cf4208840f1242357c99a88cf0ad216040d889350fc2211c2d084b112590e064ac88310eaa162439e88b90022250c2e586a7127615ac1c08379119e0d54a5746a78a4603946d88d6923b63cfc81c820d120e3f0439083111ff9172e3aa8589021e04cc49d840d881610442b586a71b9102062cd840b081a1ff41ee96690102077c2e58041201a143480446978eb60bbc359450385e2322227dc4cf02da04ac989437ba8a217620ffc10f119106ee33185f5037606e469480d303fd038e06c85f4804303645f04011917200841bd81cb284a0e2c1c480a7013a038c00889490d2e233a071c0e301ba0cbc0ed437b80420dec281801109f650f44a444fb8022102c208840d102a043c4a4893b09b6243c4138959105e1c0427d483781ba373a40ac8cf106e029c04e8814906f228c0e34815865e3802281c58f0a050dee010801119ce4f7c4a4893b124215ac4ac88370e7a0dec380890e8d2f161c281c90f0822103440a438388161044207856b0bd5008601088a48703104420781b110f50dee2c38411081a13ec34b8775070250621bcc411081e16941c1884506f60de43f243838822103c4668381070621ea010c0211172256449d890f1ad2140c48348399062248441bc75512b104f609e92808a0716341e9870102b2140c1ad82f92759032606780c88c230eec1ee86108bd30eec1ee85e8906300444a44021802200844a4482580764eba28dc0632cea146a407c0632619008601089588ed71d6c42a40218ad616343b5840b082210344188845108e2144417886110521fd427d84fd07020de426d8701029a043c0c0882507c6203c46283dd00424cd2418c56b19ee233c6538920904b24843d8c75507d51e3617991d4869f08441a7476b8022104420781b10b1e055c3b588370eea1ec40ea8383104a15ac4a4401190721d74008856924f5004641c875d002249ea376c36d0dd900464ac80110af620c441c88410f1a16342c88ca711951e3639e883910b221042058411081e209441584db0f1a05348bc8863116a22a4aa381571129218e42c84110816103c39e88251056136c41c811910c61a5c3809547112d218e41c88412a8e227a3c6c83910b221043c688b52a8e046444f48618822103c39e858d0fc91a5e208840d0d2d216641c892b12751e3639e858d0f1921062929263107300444904831835e06c4407c8b1194e22a23c6c411081a1e32064c0c9027a22723fcc4611f12131c0dd81b90ff205ac21f938e8ff304dc00b842909d907fe2148016802300449e98579101d0046008880f0af2) (q (ReplayFast.packedGroup 6 0xdc3aa8c610ada364c06b8c0706be2e443288a590e9e0bc4122890f179e14ec29f85410862313c1d582f918e6046c20e84db104e20b43ee87a50ef6093449d831903ea236201bc37b01ae2dbc7008037175705b40b785de96df30cc2c48b2f182e57ec52a92931b410deeafd808514b2035c3a7824506f62e9a218c4c70a4235fc8748f29052e42da1bdc9c1186616242d188470f3a4aec52a80ad006d0916178859b29f22dbc4a685210c8a012a042cd8b010a328c3288b5b172226641af85890b4e21443fa84171b5213ec5124085886209146c583c901ae2eac27d9277010a50f46ec837a9757585ca8b8dd9169e1af663086839c162a0a218cd8b19d237da122cdfd1b96362c1e480d70b3606dc6f582f11c36131c63482090a4235fc6fc85c5086219ec34186bd117a0e4454182451d862eac5e74e1b9b960f2406b8b6f06f622f46ec867b07560ebc97a8d79146d0dee1bd8bce9bd737f46e58d8b0792386c6428c030b120d7c2d388510fea37ac20b8bcb09f62a0270dc2d70baa301ca28918c9bfb372c6fb8d8a97571484027869100f909160548245051510c62908209098e374c97a8467072213acb39843126921b4a5b7c0d729f22eac254843d16dd2eaea7c8baa9bef035c4f389b30b12169c42887f51bb2234c1d789a509f625a2122d1ef0489362e5b595fb01ae37dc6558e011dfe0f140b78c331b161adc1508fd49bef57ec6fb4df99e5642f414b90f09bef30cc2ea8c2e9be7046476e4df1859e26226ecc8bd1db219ec14c829b09524be478c480b8ada202a6eac24f07f1374669f8be586be301a487c75513ce29642cd82f10b4621243cb8dd115060f040568c6909f6071c6398bcf021e243c60383ab05f2062c5f2814d03ea077c1ca88d89ba3168c3aa8c0706be373e1d783c910a21fd416983e69b97585c634943c9b5f0eb4a584da98bb22d426d2c2d31c25366e1e482cf2a7d36661d795869017025c4054b9f82322e7a6cac6252425364e3aa89e69b230eb46fc4d8d80b23d22042c57f0b3602140538dd4806f166c8d381dd120a0e240e481c7006e03ca27dc59b09f63634053809d01ba07240ee4d8d8b3613ec09d88370392037448243f9876a06bc17c83f882770efc09d81c6920b469c1ca89051ba9362e97c91e10d0e12a22f9d2650be53626a8b8ca124f1361e38a872d0a31003e104800e9b0b1c5439685169aff16646a3d2f91a8e5a0a654c039006e3334a6546318c62435c856822b1d1918c6318824119510ae62cc8209057110ce01d8432845b40947ea822d1fd126862b689a09af719f440f42b9a8fe0ae26b8c4b70ba9351e97c8d469acf1d04aab4d15a3de345414445f1a6f202e42f84d5b8e7e07bc3134d519fae3fac1148ffc9a9b3af41434d4b8bfe563a6a2c39b021a34926a0cfd51e2e3fea69ec6a12051090e12182471cf132de12980888d23017c031938e881b166420644a78b3212a425392a908ce18b434847638ec6418c84b822721e5012e26386d7009618bcb4b4731ab2a0a32025c6d900960ca41c88730925b24b484a8241196d34e686790f30462425a698d0a12202089c8334d2d8f0a0e4439a4d298b3e397462545af8e0e16ba693d50b1a4e08c4a6c4d279f86088c7ec46398c7231ba0bcc1791c9509662e782589a331c54980949c9a233cfc81a84d72019343e93296669a0743bc67d916d0d4245ca67dc69b0d5645ba3b9c1b90ee519363268dd299d315b44e84ce38e321b62668d2f928124e848fc92d9297532ee2c080b9297232e69d791e8996f08a47344cb18a1a4baa31cc75118e50176305828d00ba19ba220c44100be018428c87290c7132a61148e708be30a1c2f8860b851a182c1434255a5221a4433682548147005c0518088994715b45bc451395ea17545784307860e144c28b843f23bd32861d98a54991715bc65d431b85f2045c18d4c89806e49a2498c9310b452f9608d85a306321dec4284bd18c1a23da5d5c68716df18344794a5994b22d1e3ab964294b330cc3a88c2e93af14842f449b5898e148431149a1896a17524b2cbd517a610745e849598dae1b5432181ee816f0ef405b49578a9a475a483c6f70c8a1cea306c42b0c1a3d3a37dc6fb120d253e263851300da4a32331cd511a9e198a4a6c2090ac1252e1e683c7157d2526336935c928f15bc52a49438ade15ac527493b979e31ccac48a82927346848ce865d9b8619749ff4695a2e21a548ba485f927224ec223885e9277406c22a8e4692734024807844f1c8924d60dc954092674c249d7828e84ab0954146492d9d0a429411590cc9257162caee449788c2125a490c3652ab5247e1e6884510a255a43fa87b081cb03946d8491b8a9a41ea072d3a301c90c861cd83208cdb19b4332801c874f4e441d34919879a37aa48bc3c11a063d3a38fc71f0e5a0cc248ac70b0e2a0cc2489c3cd07ae364a487c909136a0d5c4d3490d893e5a0a485c43d0e0e1462484c35f06ca2e72483c4272c6524162a780889207133437348ffa51e5a0a47ec35d0422428a469c3ab19511b0e26386c32d0502ce0b588d28147028c05948f98ada318247bd4f911e61c1c3438cd091e707bc2b086452ca10e0e29084c7070523c61b288cc91d308441a448e7898e15f45f248e1887e146246ec4b12425234e0b28016919f2bd4465c75115e1) (ReplayFast.packedGroup 6 0xf7465f86b3097a2fb459c8a69191e2ee2025c5130862274400782f30e9e2b6c465956b0f561e5c0258c55126257a40c5493185e6046c9e28bb88097003c179804b05732ce429082cd0572425c1088bec8097144c00782f30e9e012a465c15517d91a462588dba886310c42898751001e278c3a88691194e232a348cc4b096216242d18845234252f460144318862003c17993c50a261d3c3c6839511b20f7434889311316272c2588a7c926316244988a7d09622b446208be3193a2ec253ec2cd1fd124c654a8b131642327459f46918b320eec2908ae3249e177c069869101f123661dd80ad11b229f4b344431801e329c2c48513001e24c44b482f308622f444c58da1139637f63ce84b125c92f464ea85890e9e23cc4d28bd1139510c64bc882d05e610c2498c00f0a260f5c30b8931101716246fe89ff152a2b4456f84b1101537f62c486ef0962168c6dd884702aa1e745238da1164137e66209589176124c6007851307ae185c29082f312622b446fbc4b1204524c637784b108611bbe52f8b330dde2f8a218c3d70b1224c421846178b121d3c176804b11e6185c4ff8ad1155e2b7c5e8c4b11915185e2c48bd109622f8c5d8861722d123cea7c860d12b21a1c4794bd18b1236ec2d1814d02aa211452391a11932370c5cd80bd17a1012e2cc852100950d3e1b0834e8fc30f5c39e95e48a27144c5bc87e10a2631823f0c7e10a2631742ee8891103637ae4c985a89ba32b6456685d4994717544c9c4b718751f86289800f194e37444c98a9f19461f826e8c51318c2003c6538dd12bfe50f41c196169ba3003c653851315b6003c3ad82f3003d372ea3392289207241c0f8401f87ae55e433080bd0cf6007c97c84a88fc356445aa45138fc2144c00782f312061d6c1668ff48a27144c2588b709207240c3f0c7e10a25240e28984b1189e003c28984b1194e1d6c179856d16660ee46e591d5278a0e544814dcb8eb62f8c52f8ad113960554262949b0f3a19ec95d895929f22ec2481c0ad11b20c1e146959701f5012e0258645129a53e438286f1060e240a6d4c58915e9144e6d4800f0a26329c5524da98ada36a4289cdd11b96144c0074dd9994e2bd2289cca70a2537466e585a9108a46842b68dd10baa300ca5e89e29ba315b46cc4dcb801e1d6c81645138ada144a6d9c66926b936a64cc959116b536664f38d8bab22301a4b5ca492b2225aa6a6c3550319349632a898a99d3195454a4c4d8caa2c82361c43d08f917065248da11645122e25884b5189911f68ce91a10b324164ab58d0d0aba122a042d16721d20a6c794402996ba5644553400f805211f46bf8d4d08fa00a40078d250b8250f404295fe8b83318467b88510fea36945bc400f9a9a1714007943d0b81003e0da857f0d8633a46b3816f08d2003a2e0c0291a9a3184692847d0b8233dc42887f50bb213ec5dc4acd95b212dc5664d4d88fa00a46a68d7f8eaa3182212c1810849353623e80291a4a1b7423e80290b8217bcb0b83eb0fe6206c6a68cf714d5353623e865900523182692c02913a117c61e085f09a1f1b046874d198e5a3462220c7070881028e69280a28d8714843614d378372570a3d8c3cd0f6120c63a988309a671d4c77345cb87a2172a1c3c00d070d00a623580288be74a442f94cfb8d6233ea674c1b52b8d0c6e1d9831a86430ef419044c98e7e1322608c3d3182119663aa8658829729640a54ca18756328262fc3cb12950b86904825107b60b841d083b91a9930f61e58e1094430d845104c1182b23bda5b7c3cb1b651e9e2c787a6937330f425b8c5e91ef0f241e58a9e805300a4258847d11ee245e3aa8c4e921f1fac6d248f7805211f4416887909622dc4458c56d0a7633da43cc4b1189d20b625889ca8fc312d43d2c4b118951e3e1e483cd07962a9a3bdc3c907962a8a381c84510a21bf49c946dd86be2fb22f7c3af14d117061e483cd16f515062b783af119914fe1af8d98898b162c23fc8470b4911f660b802908b712c46064037ab222f72014c029006e116c22fc7551721116e5b58037805200dc22d875518c22bd44f387550ada0f246dd8155180d116e01b89c12bf62b241ea8dbb02aa2f72014c037005226645528ca30b16169c42291a124322d6a22cc2df1c2504062b7856d143500a601b80290ada57fcb0b943d010b0e0c6304029810a00a408085890a7d053e20b835f157904060428029006e2bd42c5853e81830ebc8c781811bad021601b80850ade15b46088ac118320e0c5264085806e50dc01484f70b4e2114423884b2342204c619873d07ae1adc64d867b0d021bfc04281b1125655ac90c80bd029a053c96d84351ba6117c3f08c17181a1b743818879098a107403a845a805300dc0148ce9079225e42c595ed0b4e02f4422885123421fd40ea8d9b029a279c4c585d50dfa278c2e08cc5134a25a4a98891711ed00a601b9437137222644e1896f0b3215b439e83d70d6e326c0d885a7125619ec33f8681108a211c42580bd018202fc8d08817102620f42548dd3136e07546ac843508be1f8408086dd0a4226ec20e847d08fe116c22c80290bde22c229fc5a70a7721443fa8da486f748645ee42458f1e001a042cac9006f021401b86511b261d546038c6117220d7c1228b4f075a0b3c6e883e715061fb427d8bcf1a6e34ccaf24245810a))) (q (ReplayFast.packedGroup 6 0x337c4228847233a1e746848dab1b422f743ad8855197e2c1a53ec00f136e329c61249b7ad2215b44db8c7d00521b1c57a49b7936e337c42291a1233a18644e4cd09157926264c48ae6936f2b9c2b685a5131321148d08987a4322fe24afcca7184d23ee5fd959115d122665138a010d8f0f54703400f80ba274402e8899001d084e25b85a8801f003c18f86c7042601745f68adb11f6162c90c83ab23422ee442295311b92315247dcbed15b63414630487b879621ea363c05d0d8e22666bf82128d8f0174534805d18c2084c02e86c71bdd10961d7856f0b160f2c2d288cd084a4db23fec4b718111b1e42887f50dba105a109c05d0426305a30bc3ad075e282a109c05d13a2003c0f0805d18c2003c72b805d0ffa2b6c1ed82e719b20db457191d50e2a1cb41dd882d0b12084c4228dc90d8e0f6c1738cd906da2b8c8ea872b0776314c6e58617042a34623fec05d15b6017472b882d0ffa264cb0b85890b4e21148d0921917d920b63a88c5c8ffb395c02e8c5c8d8f2ce45dc81f705b61ff21c8c2db2bb10e0e3638b4e812b195416e809480bb003c0f0805c812b0eb455c837f14f9017604a805d12f103061048390812b01744f3809500ba206404a805d001e0e0c3a780c1001d1d164c58da112d10e0e3a290e6812b01744f3882d00ba272402e882d1cc221148d08dc32ad621443fa884b10260f64721858b001e0a4c72c898912be23ec32a94b3113226a40ad8383137626dc04a833691f746749ff898112fe11f41c19569086a261c4c183ef083a23ea4afc8510fea211c3ce83d91cce26044af83af123e25fa733cda12966258a4c4c8510fea0f644c48cb5137d396602e882d1cc221148d08dc3017a003c8ce93ff0cf60b8c72c82c29c8720b402e89e71c86272625884b51391390e7308845001e467468686ff07b60b9c8f382510b16390c8ea8cd90e5a084a721ce43131539862c5856d0b4e355425889c8905b01744f3805d105a003c2b683d90d6e19ec1bd4e57801e1d6c3a280c09c8715b42d388472c1e25a2363c755165d19de6018751180d119e1e694b2842746748d0956b1ad60534a4e405d9cae0172060c2eb0b321a2c9ea86d70daa119c322867680bb017406086c70ada084a363c0c100ba1b1c42887f508b22bc2325c68b06f70bac06c9402842716a42588cf715a50306721805d8ada162c2d28e610b1603042b6800f108a21448d087f52432300c25a82131a1657b459083c1015a0b8c8e182510c1602f4337864b058616648e8805c8427084c1bd4095812a00b2730c213001e39842b6858b0b4a162c42291a12432301c422919d27fe19ec2c583cb2342075c05e82eb280539862c5856d0b4a0dee2c5884523420dea060c0c11caf084c72b4e5d95921d5457a4e578d8e2962723c9ff1b422a520a7c79d1b422cba060c6c70182053c57a85891aaa2bc20a7c0c11c8e2bd44ff88510fea053a723c0c11c87084c56440c18426162c2b680c10b4938861d789fe8183162c422884710a246843ce87f524322f742d580c1148d386e5018d0b14691b1e363800e8f670eb44f446c785d6036434580f901ee50bc3d94213801e0f6c17382130776475466c874f0eb60db439687150e562b8ca3386750d8e2bc4674908522f608e487a46c78b161b1c70d8d55108a468490c8c4d2061386e2c58e471bfb37246374ae385ce094446c461787762b8c92785de8427003c6fe8213119e185c405ca830ea22a0230bc2e70b160f6c3a784bd0c2e162c3a784bd0ea22f2c95d8e430f35084e10989ff0426003c6fe81af07b60b9c3a784bd15ea2abc39e83b325761e6c55e83d305f21f7412694228427003c6fe874f04262a0c2c583db05ce12f430bcbcf25761e6c8d09219180d084e1ec800f0ada185c109880a8c2f15b46fe83d90c2d37f600782e71bfa386c57a82e71c3627fc2c48af11c4235542a488471d062aba70dce1b1506162c2b68c850f4635545a788470a921e746d58bce9c37386c72b4e59a3a211f272bc58b1502355442291a12432291a70dc58b07b6395c8d091e72432094470d4e578b1615b43cd88451b5636846aa8bcb0a922d2a6fec00f1bfa27fc6d485bb155e4aec3ce88471b92084c56f447f8f3a11fa6fec00f1bfa15b4729d591148d37f62c585bb0ada394c12885a5108e583c6fe4e5387b6508a723c8451c874684720d21918051706422884723421e7490c85c09c7f19ec0114e2195e21e8c54a4e1b96421e8c6014b159b56368458a4b9d908a211c8d0879d243236ac5ce4e1187b658326fec845108e46843ce92191b562c1a170c08b05c1376617383db01b21a2ca2689dd81ee03e401a80ba8e8b0f6c12894228a270f3c10889dc80971624af98744801f012c5bc804b0a26003c15ccb910ea22e3a007c04b1722003c179804b0a2626642b6874f1bb22894359878d154a0f1415c8b5a9bb31624289800f009626642b68dd916062dc46fe8da09bb315b43a78cbf154a2d6c1ec82b982aa1a445b8404b8a26012c2b68569001e50f4b0b8c610ea231746bc82f30571327632a8a80919736845a7404b8096232c6304bd18f1a0e549e288d894fb368404b952c9197232c007804b1bb124c61dd86b31562519c16695d89197012c4f383d5180e0554218c691189d012e21885130ea2317400782f30862144c3a789d10096) (q (ReplayFast.packedGroup 6 0x2a641aa879310b2043c99a857f136e1c040ac802b0e363dd24dbcb9b02362fca42cd59f1212062a377c2f302ea4f1449196910dde2ba45fd8b87168a05541668f6a8ddf1cf45738b8516862f145fc81b1049e0ec442c82cd0e861f32280c34d003e003c2808ca70ddd1a46415869090b70bac25d46efa89229541c1856d012e0ed40e1879d108e2a22348c1af10b514061a6801f001e14041c18a55184a39746d0879b234218646194501801e1404b488c7d0d2216ec57a89c90f521e745a78da115051a4657a856d0d221ea43ce8b1515051a4632589c88a035a442b685010d22168c25886ef15a11a46422884723421e7430c8e468a032d0c5738a791b421e6c8d08ddf17f10d36280801f069a1a446194501801e007c1a68691184a5124280413b878202b4178813b038e35e4095854b01ba26da280c56d0a022a2622d85a28a0321148ce882f17ba1c040ac874d0a0219ec21a80d709511a463a78cbe869b003c00f874f0ada0d3454486910e9e27c2544c9f118490d36007801f0ada2a241a686919cba30cc0ab84c187b21a44606434d8ada0d3457a8c0702ae0f44218434d803e1d3c007969105de38442b684c1154a2af44ff83d70e0205641a69375155d130617783b90ada055c1ec86190d221eac3d787d90eea224455487010e9a30441418cdb0a0219ec260843512b21b5c92a8c4117621bc418186e70e2e1c649b34aa987b215b40ab869117c52a668d087d50c322af46088aae951315b463e8ae707b22fe40aa8691188927c61778bd092bf168c6dd895f07a229224e4d2192c56332a4c4cd9b154925ae5a18d9b170924260ac8abc91d3161c2d248cb875a22ee25a82dd259122c616b8a108bb30f242ec414f829e295244fc89f1466046c53641fd879e07f23d1c26f19991e26396872b1cd50afe3638ac881b71e3c2ec401f857e036c00f856d001e1e2463e85870b4a211442891a10fea5a2c3d181e1152e36bc55f47a38b0e169442887f50ca2229c1af87a2914f2c8c6cd8b5c8f47161c46683ad169d1e262b68789078202b463e85870b4a21243cb87a329da071c087812b106e05341b4818a8f13229c4848788914f0f143288c5f04a20b8c47d47898ada31f42c388cd07562f3a15fc0db1506036c00f800f057e31f42b685870b4a211c3ce80db11950afe2b68c7d0b0e1694422885123421f543fa968b06f61e245008a27149209441ef80d505c60d7c1e38159057e561c10793ec8f130ebc3c483c7180d1e262d288510fea1e221bdc58706f51e265f283ea8a770ef412888a7218d0dee29d85a481b7007c2b6837b19ee21443fa83cd01b632d42b68de10e022c821bdc0db003e003c2b6896b16860eb447487b081b7007c00780db079a15b43c48a7d1bc233dc330870110a219ec3fa837b180612d42ea8abd0ce62d6a3c4c56d12d60f342b68bf918f256448c684b50baa198457382cb170a19ec339437b8596384a06dc789003e003c1bd856d1bc21c0453e82f1117622c45ad80db157922ee2b68cf710a21fd41e686610cf629f46d28369082e289433989fe86f715b445888bb0fd60f342c4919d0e9619ec1bd8b84917722ec5fc8b852b22036c573496b8fe6206c67b48bb917623a61af8bf89177105c53c4789803e15b4007878919ee21443fa89191bc21c045cd47898f1212c462247898b1215b42d388510fea24645e242e1886a37120fec36111d100a638093c2803f007c6198ca715ea15b46c5401f8052007c2b6800f0b121e2445d896b096a07f42d08845233a177468482e083fb07f425a85890ada57cc2ee496b9806308c6848701213205644468ba50eea35a48dd8c1c917716242b6896b096a22ec53e85a1156653ac42248bb958622ec5eb496b958e29f46114789803e329c2c4856d001e25ac6aa8845234246743c48a7d13911e260078ae70b12261a3b3c7670f1125ae2b68c0307a631e43808c9e92bf211c3ce8dab173a2ac23d1cd9915e905de60291ed15e500a6014817706eb329c619417782ee00a400f8ca70b0e15b42d28845233a34245ed85dd05c307845a941778052003c4af8029003e15b4007858905c2308c52884b50f46169c2ea8b29108e2d94171879d07be035431981e304a236ac2ac82bf02ee2e82170cca70053007c007898913e230ccb488af50ada1694423879d1c0e1b1c4b585c1173a0dd401482e1038527c6b488c7b15d2355442291a124322fea4c4c00f2d22007c2b6898914fa2b242b68a7d0b4a2114423919d0f3a34244f88abb0f4636ac25a85d515122aa42a48a9893135a445718ae513123552571c56d17f2055432b84b518f128666b48c1e936f07742fc80f091f70354aa64899994e27e200fc01f0ada003c44c9449184a1694422919d186634245ee48d98a6640e244cc56d001e0bcc3ad83bb278a47543598395078a05d446c8f8128ce3f3444c8e0702b22a240fb8aa891331d6c17991d50d660f14203856d11f615b481c86610e5e19ec36b401f8c96007a103c0d503c64f741c6954a803f15b400789b7003e329c52b8a511432081c3808a3a803f15b400f889893e329f468489ee9133295c5288a7d13e1007e2b6801f113215b44ff8a7d87b2381a00fc75b05e615b44fc8a7b003e287a4dbc00f136e15b453e8c7d19be211c3ce8c330eb6215465f8b1494fb003c4db856d14fa) (ReplayFast.packedGroup 6 0x1d7c17985b7278a462c39786d70db24e849f49228808f08b4325804692b31a2c4ac466986ba0d8c4ce446f8c8a19a436c408787920b4ca5340479382277c116804705e2279c57289990eb225e44d98ae90b2e0b4c1088fe327524d447e792f10e5e272c23792f9010d2b969cc82f113322b94574c35d13652b961e6875912d226cc57283af05a60f9c3f591a123da27649e488f295cb25a44d283af05a60f9c3f6879d2b124f244ea46fd83e2256219cc3cd0f361e7437e9496808f277c1168339008e2742440c5252751011e023898a88df582c90386d8808f4f2c4f3935312d225e46d0879b2342370ca1480bd008e1a2c254884d1a3d0fee17c8f1e8673277c11683390b2e27044c5899913a20f2412782cf13ce1cf43ac93a9103a1e2c2da89cb0a4a27544b48569083a27640d783fb1b4234fc440858d09861e6c1aa89a50fca58e4237900a8673277c11687591382262c4cc89d112f20f2c1d6824f059e06c44f3873d27c625a46d08d3f0f3646843ee956b067226ca571c35d1a7d2b0eac4836309cd2afe04b951d1b4104ee27d813a95670f241ab82f919ea0b82440c575012e220469f4aa9859e0d5c17c870c953348449e745cb86ae172a544c5752ca927266689484936f035c07b495f8d4a40f2147d30b051d0c8e191907e9263258c4dd8121133d11de1a287ea881f445c7748477224d08b64ef840f0eba278c4e8893113c627441769361080e16dc39789cb297e12cc116440f881e278c4ef89d1273224c633a8d25139612cc813440f881e22864f389e30ea62702207c9d113ce103c4f189c112d2277c1e683af0aea4d4c4cc8e0b10620b5c4c5858d07da27643f6879d248607044ea81210a4a2694700816f02da016492193531dca006c30683f6881f274420789788f271e4c4f3488d92f2279c4ec8793a9c626ca207c9b313c6279c4e08969114216441d7840f1062024c1ae82df187a53440ad802c869f0d7c1699453069d1e36a878c548dbb1b7460b45c186ce17023b5c35b0b8317046d5469782b2055c55b46118afe28bc08d8a628aff045c08c8bb48457007c1158c608a7716241e98701005214dc64f42398ade29f2115c01f045620b42c4800f047214dc2bf8c58847308e400f822b105a003c62c88e9108a467462e85dd03c22de211cc01f045620b42c4800f047214dcaff8c5d18b2055c30c949b0f5619ec33e877516f213f421a80d9095108e600f822b105a14ea115c01f18c2003c00f823918b214dc29a822b182e1d542bfcbed005334240ac8028845708e400f822b0a6e50f42bf861115b515fe007801f18b2055c1ec857f19b508e611c801f18c108e611c87550e9e08ac00f8c1716161e3400f800f0f26316211cc01f18c208e400f800f18b237842bfc70117d914ee0078c5914fa2b6a11cc01f18c208ac11c801f001e14ec53e857f15b514ee5858c128473007c0078c5911d221148ce8d09172a23a4422919d1a1229f45e98ab707761a5c3ad94672bb62c62115c22b003e29a463083690cb108aeb0b853b0472007c1158c170e9e2152115c22b003e29a46308bb925761e6c3ea8c1117d914ee11c801f0a7615fe3b58c168a7708ac47488470f3a007c5348dab1771140e12b80168473585c00f8adb047208ac00f8c170b7631840ab86190f562de45f687d90e020d3a11cc01f15b608ac00f8a6918c20f649528bb88457003c62c801f803e08e41158b4688630d941d583e685c30eb41e48ddc845708ac00f82390eaa0f8c0078c7d08622bd42ce863301ae32ac5c885030a7619441c4838306d20eb416783e70fd61fbc41787970316043c1f8857f25d60b84639484983c22e42218c7550ada10c2115c01f0472003c3aa83e30ada31f45418587111a08ac1c18da10f3a211c43c85a28a770564603422b8eaa2a0c3aa8879075e161c3aa856d0b4632644228847109221445e787d50f3a1e5c3fa96550116301c178835f078e05641f38dcf031a08ac5c8834905ee14ea446c75518fa0f8c2b68e5d08630f2c0ab84308473007c11c888d14b117ae23b84710bd51a463cd86910f3d2236653817690e70eec9b146eb87a22f720bbc23902ed170608b953a82ef003c00f874f0b3e052c467885b02ae05dc1dd85c1096a4d8c0ba8c03297e3da41088b8e8b83167c0a5874f0ada36ec1e283d507b22e4417391d482ef007c467800f10b6055cb4888730b8212d4540888d02ee1bac5a645c18ada168c6dd83d90b81223630c86eb169521ce00f88cf001e216c0ab96910ada21cc2588d2890e7167c0a588cf0e9e0bb46dd83c5097a36ec1ec895e90b721cc63e41fd85f207f2280c15902ae2aca1a6c2cd2a5108e60078501047224c41a68c33184a35a460f8bdd02b21c046dc8775111a1d3433d854581ae380497a84a91a92376c036843a89ff056438091ba869b0d3428082391262007c0079449070630945d38c3307621cf45ee815906b6304417c83d30e021f5c3ed87d92b5a20cc33d84ff0a8a1f843ef8b6b049a216a498c01f0e9e1e361ee878c898347348dd4239801e007c1a685010472309472e8c3302ae15b42604859859a05647c14239961608e2377c3611e8d08e6007801f0dde21640ba83bb0e9e248c179840728ce24c40ab8f6b1eea3d9c39782391eed24c63a78aa512622a5a42cc6ef0e9e1e4e179840702ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268c9a283fd1a3912e684883fd20dd0e1612d95bd0cea0dfc3b0817d19be0dcc899406780a21d3c4d1814a80a30bc402882f105e60bac033934517922d24321957b059608641c2406785e2019c028cb4917920b2c17882f305d6014425c83b118560d8c3ef87ed1716320c5ff8d210fc112e6615927706e608162e68c8280cf0bcc5e495e118b62f241788b4907620bac165820500ce08349f492711d6e4d0c25f8d1c80cf08145e482f116920ec40fb82eb059635746418b8b07ae019a102c2f318b62f241788b4907620bac1658205041a4fa49389333268e4d0c25c84bf99062e2c1278b8b07ae2ffc32f863d198211ec6c044b998b62d241b9865f1db63d3485990c9012e135c53f942518d5081617982f116920bac1658c2b1716093c64183d7076207dc5ff82050c7a4b649d08d750e8635ca1c2cc2b040b0ec40fb95a10cbe354c6418b8b00cf238c5ff405185e201449a2806705e62f245a481f72bc23ee2028c2f32af6014407782f11d6e1afc0338bc9135e41c476686cb070a316a028c2f32af6019c17886bf179226bc0288205268e00240069513008e4a1459b405185d6397c97c869320e241b472d8fbf097e41a43658acb00a203ac766838509711afe17582f305e20e5e165957b0d7d019e1788b4905e2019c5778bc91d6e07dc7e6872d1f81019e17582f305e20b2c03386cd072e2f249a2872f0c86086484381f715fe2c7410890c2872f0d5435f406785d60e5c97c806704324e848fc85cf00121b3c3968e1718910e5e577806705e21e24938820d18920e5c396895118b51e2657787890bc52bbe1aa82f305960bc417586bf97921afc62f92771692320c5768b8b1a4a2ffa471c24f0c791afe59583b115dd019e17582f10d7e238c61692f923c2019c2544c2d85e233d25ecc00d001205ea577cb2b16ce30b45d18ac517b22bbc692c24f036218f268ecd1d1a4a08c41238e6e9a4b43141178eae9a3f41e41fb4d1da25a3a2c11990aa9a333aa474f4d0d80da05ca25fc4bf1f7d33d69f4906499bf0d9c1b48ba2897f41b425f906883bf155c0ef4cdb84a6005a666c0a9252d30a61d78830971330a416f82d3171131b66db885d18d930a65b382d518511d9e98583f6828300240a0428f81b2089416140c3ac160a3a02ac0550ece030a65ac5751d8514762cc80b30a3901c67de807100f20162038c09f1f7a02cc668807100b1145603581aa83bb0bc40fc40dda88e3ef406e410d865e15342a581df03ba0e4c06780dd0a2a043264fc0112365326603d832e82bf0ed41278d9b0fd60d142b983b50fd61fb48d0879d1b8655acb2a81c100a60244046815e89ff163427f4c09aaca068a011c2eb0d16008a5fec2d900ed2f4629185e896bb24d42eb44c18b1a304438081590981283e50791ab28011a9e06c85990d4d2b0e3f0888a95130f640ae870124a61d3247fc3b5280d223e168933a91132e341088c0090a700540049552906f11dc6cd46a788c22f842b384cd044910a62148492893308349f4849884d355cc35382688fbf0fa491783cd17191f3617a8d1c8f771fac6cd477d81fa047c016415f822a057a24bc599015e06d424b425d835e0eb408b825c8ef3093c6cd92e92ae51dbe259888885df0eb417741f9854201ec0fc46df8f8e144a31ec2f90e7a1f343ef87430fb24e2a187c2cf075e06bc3ce830f03890e167df847920dd0dfe61583852b960dfa1e0c2e304a22f421bfcc7f070a320c0a5804706fe0f0416f8aed14fe0ebc2e6cb5916ba2ffc1248c76878335e41e088b3015a153c0e3812515da028e05680dd106e059c0514385870a31fc3b0814b0b9a0b8c16f8ff48b9b1d840a595be870b320c0238c7f0b22052c1bf838519e211ce1e68b8b179250048ca88d088e3034c00b437f8ec2052c33a95bd06fd0e1653f83af10622e2a1a1c59107ae0574380874d24a2223c1c2937285ff474494785290b32015c47f42a788e211cc29c42a1995638041ca816302ce0cbc02c93b284971f543e3919d0cfa36f410883430b0a0a9c1c280bd069205340ee4249879a214a047c1b1011d07e670080d702c6059c049c05901e1023e1d78753079a1cf420b87ed0b921de203bc3af1585001e16983af0b220f3439e83ed06721fac3f687f1151233e48d0919d0f76023c049956b03ae4ffc68680fd00a60044340867f053e0a843b780070efa1db41a286df0b9a0bfc0fc83630496092431e80768ef316441d78575079a105c1928c3d10ba1fac04980fd234200b40eb425d8aea025c582879f0fa21de41ab82f90632097469f4bfb81d64bd25e8c3df11f52ed61e08025116602b40e38125174b094c5cec017172b034c0794b8786de3f425aec35d17fd2d4e03c801686ff0bd416f910480e3034c038426d85ba1e843ce87c10fda09b41bf865a83a702f40e981a4968f049c09a801696470b7c1b183ee84a7094c9d941eb83d207ac3ee4b198eba382258ac759275214942da8b079c02035c70c8ae5a5ea4c3497542ef85de4f62393c7271be226fa393c2d705a22602185c65506150bbe9748d90845b025c3df416182ea3e6a023c22d13be011c17781608e3719c425542ef85de1d7c2db846f2c1a462c397871b0e4e0e4c57286d695d326cc38089d895cb49ec5fe81f082c3011c4ef8161045926762cb935a82c326740b08dd8933b) (ReplayFast.packedGroup 6 0x29dcaba80bb08d212ac94884d328f924161eb8a53140e29343a8878985a229ba152c36f021a035c2ce8cab1c021d0c07f8393071229dcaba80bb267211a40c881930956013c483868928bd074602a82a5194e1e244e190e70f1207444e1404b8e02012a3c4c22b0846295236fc56b14310dd626194c8854b0154152874f10aa1b7c87383748dbf1d3c42a8a59036e08ac36f8387261e307c08c939b0f3e1e5c6068c3517b913263ce8c73101a2d3a152c055054a08ac26445cd9a1226a2264cca713810dd665389c2854b01541ba83d705490e1e0db859d09924ae20a3c67b2571015602a8b51135e01544fd81470f12173451b833d81ae16746558e010712058c0b385df070e241419e47898eae59222e6c56f07922d642e68bcd17761e245e345cd96b20ebc2c4883117861afc5cc414780aa18f44d780550b9a28ca051c1471af222cc092854f014528ce1f180d716b238040b1816714ee36342ef9279147228cc35f8a288b9b26bc2b783af079229dc04596550f3a1fb42e64a7799560e547008cc7276632624fdc0ff135f01544d789fa94df162433e865527f126be4d7805504fe28da4d7c055135e27ee11589a4935f015431e80550792035c2ce92af0cf602345e748b1816219aca5488be8c3b266408c8b7e80ab015445889af13f62e145c8810d020218745ad49fb845626624d7c1e7001d252647683bd0bed22c602a88b108462892458c0551161238e31796809163117c06b95210cf615bc3288661172113263438461099207c40a184272a4922963ab89e28fbf0b3c45847cf859e0b5c5a54789896a161c1d782d7242d1b361d682cf2a510aa62ee8c031a1229da02ac3e3036e0154154874f0eaa296417886df0d9a0dbc60382d328811b7e17880b10cd636cc66686d927621254321831923ed0aa602a86df05511d0e1de8cab05420e4cb4f46df877a32ac1508393026a08042a2c36f06590aa602a82a90a8a1b348c98a828a8b0aa42a286cd8456279a2a2c2a90792151235ec949003915161d7856f036e279c2a28c73180e0d7c46685870d1b244463e454597ca36da154c05505521514211822b03a115161e48969045616240db80d70b3a4abc935867b0c5e23bc18c88910d1a29ca154c3af0552003c11589d90d7e26ca154c3c9054b035c2ce92af0cf6023207fcb5901ae1674700816701fd07464b484fb1ad227544ec8e0113662ba40a686cc80ab0f8c02a8755070607441b78e01180e4fac93e41e78a5203720e8c75513ce0744115416986aa0b840b48c0683a3035ca90867b180e0d7c17081698dbe1faa02ac05502d204368da93fb014e0274086416983a2015206ec0dd026a03740b4807b034907465ac81d1169e545c5a186bf1641074606b859d16b238040b380ff2c2e366c3f9881b19ee1af2088ce0b18c103fe935930d255d015602a83bf1ad20d4407f867b09f6151207fc22b287a0f2407f8661131903fe11583c91b361fac8ce88ef13cd015602a811101ae167407f92ae822308ac4b440ff942619ec1e48d9b0fd646744778a8280ab545c06b805501fe08ac4c540ffaa2e035c02a83c901ae548433d8b4f011b15bc33040558ade0f240e882cf049e382c6cd8edd0fd61fb43e3879d2caa00bc04680ff00aa19eca90822b13a1015615282a903ce015207fc1af01fe04443ee873d13cd1b4638086cd9a124d346dc46bf85a60d74124463d8eaa2f3a2fbc36f0a5e1be4659873b0e6a0c0cac145cd85a60fb229ad5172c26485226bc3ad131512fe37c9548897315bc770449b87060da41704499816219ac7ac88be88e70f2c2fb43538b220574380835287fb0be41e795c109350e5e05780f6840f0f743ad8206870b0eeca33437f879601da1a5c07b03362292033d3e9268a1b42028cbc900ce329c03382ed1692019c028834b27be27ec1738b8b19062bac5ff434b80ce0bcc63f406780ce30aa18ccad7099219b2102c2f9042247b40ae955480cf2f241b1806718fe0eac18c805105960d2c1bf82e323262e2c53f922f0fd646741028c8313be36f429a95ba86ff0d2c0f0834b00a209fc1d5831905962e2c91787ed169229fc0d78c830fc22ffa1a5c06718fe0c64576834b05c611cc641434b85960c641d58aed07960fa43f5919d00ce31fc0288b49069602bc2c0837f171607dc3b08c8327fe19ec23080d923d212a424c8d7d1f7e1a7c847437f98fe5004641434da7662e721a5cb4905960c641d58aed07960fa43f6879d00ce014453f958918d60d2c5c581f70ec235dc0718c7707e62ffa1a5cc7f1a66320a18cc14b00cf2f2461582f116920bc493b806705d60144165831919062e2c1e6836303ee093c3ef87ed106a08141a6826b13be022c329827f04d23e1453f856914de31b218cc2f124ee0bac02882cb19062e2c12783c903ee0d8c5ff834b05f218f43e78319035e043c44e8a7e8697320c5c5865f17fe0be41a5406798560bc493b82eb00a20b2c1b180670fbe1fac3f691a1233a20d46418b4917162bb40fb824f04d2152c32e406785e20bac1cb4051870a01441768b4880a32f241c2805105c62d22028c05106fe337c03382cb18560ff4ad083ab0fbe1fac6418c7f1716092c5ff43fd990631fc6158aed1a662e2a1c2c06700a2096c33a95bd070a0b9c1fe8bc904b656f433a81f7152212e21feceb72686)) (q (ReplayFast.packedGroup 6 0x13120afcc171afe305c0078fbd15b6303c706815f05e201c6479804f00f601e40388cda82bf17bcb0b81b10792003c0be848518c21cf426285c91672057c62a4485941629ac51f824f106d073e1ea84a524de0b3c59d40a58d9210dc57080a5184a073c19cc75518f9073e61281cf1252225453c8425075e276464b8c7d067224e40e187eb0116562c4b541cf8b1605a40e78a79075e0f542528c7c839f05a4af8848512d505a62b58c64814b2b84364843700aa02943a794f9039e1d542cc850f11620e0c24b80bd17c249ac33d81f102d2142e322941f0a16241a24bc3d50b16075c3d687cb043e301a0e7c1cf14aa143c60f88b1092d143e230859929f2131c290857d04121bec0a1801d03e220fa24bc74f07064c3c6198497017a2f8447a867b21ce4e6c3cd87c70a262f7224bc74f261e53e41ea858b03ae1ea43ce939b13820dbc294890703e22a2a10fc24f059a4f9a0f2c56b10e9073ea98943f016b16040f280af19710296364843715c2029424b84eb116213ac1ea858b05a614d2052c6c9086e2b8405289470b3213ac45880b50a520dbc7de859907aa219c05e8be111ea49ac344804f0d821b1421f8737043e175c6e68762816b162c45885a5108a211c8d0919d0f3a19746108b3114ae20344e140a5886e0f540da83bf2a6216049d5859908c217142b389350cf20dbc2948131014a073c28780b48cf316642c088670cf216cc05e940e95c3015472e805515c22b9a545c59906de3ef4957942f019a2d1c545951295c313ac3648055086e2b244588b9d17761fcc40d8cf715e902d605a95ef24d523862b789fe8f67485425c87b2915315bc2b589f68d93296436447df8b16278c1af815519ca378c8d0810f0fd64de41708b4a8d931f7c63c87df086e01544708ae7115230943648a78915330945708cf127f6022c4544ae184562762364c6c9096a12dc61b48e18fbe10dc02a8ae707aa309416b8ae1125250fc65d8c650ad60b5c6bd926f075a2d123efc43700aa238461787df15e2303c16996170b1612145774a8b80f6005a3efc055086e23846178af1092e13acb0987df01622a2c57782cb01ee02f494e4a8b8b161fcc40d8dfc8fbf0f24a8b87df11ce584c54582cf094a2d32545c4610b160f2457787eb234246740eb80bd1ba619ec9ff8c848fbf167c5f28b9915161f7a5ccc58b079214d2577c3c907da0ebc5404a8b884a1c9a470c43700aa2bbc545800f11c2303c706800f0a520dbcb1c8c2d173212d42f74c2dac2e0b5c9648993896a264a5ccd62d05ae33142ea8a7514c22e6453548e1981e0b5c1e489ff075e23841f64c0f8582003a545c59f1516162c607852905821d8461484b722d5303e545859f17ca125cb0982d70792303a614d1b91062313a607c58b09722dbc4b48155148d2f9648887611a9d2a2e16b83c915160b045f28e2107d92f963f587f3233a206c2ee821315a523863f9881b04262b42052cfbd077e1604a1f8131039e029405a80b311c12a2e16b83c9092e13ac54589791be627fa5ddc56b15bd2e766cd8a9495df10dc57795fb18661ff42ea4b99883a4032577c43715de13ae37c84c70a4215f427585c515ff106c0dd4aef8b3e1d849d5902d096e35ec6074497877e125c4644ae981620a2a570c58b097229e2548c5c508191ff625a87fc951727dc5708649185129362cc940e91532d0c4548c58892f16042e2849685a30b4416b82cf15250b4656382d115151e9e0ae8dba886f07fc5a84337a0ca1cac21b41ff83fe01543d38337270e0dbc526856f1722162455282b916b6538c5c285290b4a2114ab48ffc949b0cdc6788a249207043c52643378ee20cda47ac36f0a5253e44818be0866f2a9419b8b91171e0ae42b7836f1522162c2d38ffb108a55a45ad4337944a162c55a81311ac659a45bc8b7f16062e3c0458655066e2dc23d3c7a716d6117c0ff8055154a2e446788a250ade23d23bec56f0796162c422884723421e743be4acb85be33123bec5ab03ae1df48c747a783fe23b45b5845f00aa1e9c5528b6b144a29bc58148f5879623d45ad815b0fd60d749164a6f8796162c16c84b88efb1df4b2a433789620cda3d3cb6b08be1e9c5b542c18a520b023d3c97d00aa2a940ff87a714de2e12526c36b076e07540eb814d017a068c604807900f60e6c98a8d9e82b7162c8d095690b56075c192885d02b62932537c3cb26da05745ad47a78796162c7de813119ae4fec678897d013a029c2ef8b03016601e41d681a306aa23320ffcb5103fe1e9c58582b88f4f266402a81ff154a29bc2c58a250f4e15bc42285a4952312dc5b84a6fa7be08aa3d3d1a11bbe2d6a0ffc05513322dac5528b5b045605541af8ddf0f521eac3ce879703fe28942b783af0382043c30e84bf170a05d45b887a71eea3db40c684570e5e3dda0ffcaa516d62d6c1af81550b1608ac1df81ff1bcd2936017802c943328643304a3381ce2866a9c8866940f12dc54e49fba886377a4bec56b16fd074616e897c825b161c3a8812d2be63422096c4b501fe2d8202ac055025a329c5b5412d994e0742064c0c9025a076ca6980f283a3074402a8ba6935f2f2c3a88bce8e870b5431f86b88733373419941e79f1653820e8c1d1194e0a942cf8761054a079c1b7810d036e167c4a480d70b3a32ac700874301fe0e4c1c4839902c6) (q (ReplayFast.packedGroup 6 0x5dc26a86f9057e096c33582d102ae05d47be85bd1ef10b4627b82d302ea2af40ac82f11ed50afe02a8437003e021c05c814f07920afc66591a10fd6126a15fca95157a05641af82e10fde2b443cb965c82ef1d541e4817719961ea43ce82bf1506543c63942bf879205dc115874f124e043c775835f17e615ac0f2cccb0f561e5c3d4882903c905de1158adf157a05641af8177199227fa0bbc9272326043c54a818b0f320b820a7c22b1592053c895822b1ad20f540ab894719961eac3cb87a90f3a2cbc52a83b50382070c087808b0df24cbc6068d6100ea3534199414f95920f5405c814f183e332c3d587970f5220a41418a550dfe4eac3a7811902ed053e564814f0455079614186ff02ef13dc2cf959f09ba0d5437485330e69053e1df836a817302e41e4814f19964684487414f8172053c6b488e106f5053e05c822b177623a442388510f3a1fd40a7919315be543c4ff414f973a02e656486c70dbe251a043c01f086e01540a7808706ea270405c89e30792161c16b84b912d102e64e08d6912f2278c4ea856b16de05744d94087845607940bb83d5199646843f580b90eae0afc54083af010e300a15fc75702ee0f5427540b982ee332c3d48157045602e44a382d11b7502e64148d690172160417b937883cb0afc0f286230d8e1094b4591a1150221142d484b72cc1188e2c38af107920b5c25c89fe857f07944a382be89eb18fc22e41e5a32608aa0a7c01f086e01540f2814f0e4e0dd44e083c92a2e0fb43f591a112f2135e8f689b2829f079452c814e85a3303425b8c2e829f053c2b788e1128e284c3e783d52c5e5a2a0a7c6c7029d079616881e506eb22944e041e58e4e07941ea89c106ea35a44ea43758b0e15ac26b921485a307941ea83bf045635a416883750eae13ae3ef8c0286eb08ac1b5c3d519961ea44148581119202bc17bc10f2756307c1ba91e885a30f5466591a1108a1fac3638df52756366c59f41e582ee053c6b48bba82ef2bc43ab8ac8829f0b4447488510fea53fc56440e7983a531c61040a59272211202ec9d92b222fe200fc01f161610dc02a801f009e039c02e8c7919e22254176836b080e1d3c052405d87c60174235814e81cf013c073846b0cea31e45a184b51619053e0bb89d881cf015421b801f009e2b9c073885b18b231e45a193df06d60edc53c8c7d076a15bc2c581b10cfa1774209949b11160bdc0a6879d10423022073c437003e013c02ec85b029e017463c856f014b35ec63e405da7be29e2027c01f009e0294235877100b9029600f804f08d601741b58437014a1d3c0f280e71016536c0f88b4b0a520dac20382cb28160e4c1db824f076a2afc0fa9615065a349ca7086f709ea242c32341f18ea207c2052c437014a007c027846b00ba0dac27582ed0a52536c6a844eb88d601741b580e709d62a045a5824f1b420ed4642879b0a170d1460144eb93422a0c0f8caa1169d0296027843700aa2bd44d08af0809f013c00f8437014a1d3c45581f0899320b463041f18a52536c0f88751180608447eb41f18a5234a48118fd7096e084460240a5803e013c3b8801f009e029421b81f118ba0dac07381f12c2e328c63041f191ce0dac0738fbd07aa584c29a852929b6219c81c81f1017a343c5f044639506175412ac4b714bd07c61b58fbd10ce02f452685d701e6373469341bb908e1e7442291a1076a2c140e0808b1205039e7de813127f6027405385df016601e40d1404f803e003c05280e705e6013c3a794f9028607c432286670db1013e052800f003e039c9ef843707aa013c007961310ce02f41b6875b0a15039e007843701ce131c2be94f90a42188c10486fb083600743a081ba81cf095431c800f27be09541ea961329f20db440c874f0b16202c231867b01ce39043d4879d101a2d2c0f2c2ed080d039e1ea80e71a5212dc0f28c0688c74f7c40584610b162f8473180bd1a5210f40eb87a923421e74422880d037e168c04584b716960bb423186bc84ab003c27583b7001e16649ef858b0cf202f45f0926b2c2619ec21e85a5103e211c54189e709920bb405882548cf30f542c581d710ce1ebc2b7856b112229d4a008a708cbb162cb0985a5108e1e74ac88bf316422034523450ba9f216645f0926b0a1607c2052c01f086e015432e80a48cc712dc50089f70b12365232ec7710cba57fc6e88adc8cbb0b043b888e7115211da29ac2ed016203ec129850f80f62d4a24bc4b7204511de5788af51ae22b42052c01f086e015405241438daa1b5c321814283e7043c25f40a586da25e455e83611391013e4888663074a013c2b285f480e32bc46bd8af4803f10dc02a80a500e230940f98ae7003e11dc19c817d036224fc53c800718f911de00f8cf1168615b41d682cf067249ba00fc01f13b107ce052807118b1057e7058a78829f08ac4e74071814a1b2421b8055001e0dbc0af814f00e21d541608a83180e07cc1c182f129b621820f9c3c9059e2b8a038c14f02be07cc0388c0f0ada06c41e4800f02fa545c24b873d098a172423b8007142511de1278d9b1c1611dc52344978d062d3a0f9c071001e0b044ff8e0b1529053e0af800f0a520dbca7c9437029e1d3c72e8907058201c452a83d5070636843cd81f1234232f40f9414f82be2b24607814f00e3003c1788e0d1f7a01c20a7c56d029e) (ReplayFast.packedGroup 6 0x906184816303fe007c1ea82408a33366c97486cc895f213425745038a06142e612815d17b9140e2c58845234216ac37581d482c70c2402e88ed02c51206422919d08fb2af457a8d0915cd11966fa8ade858323540d14241a6da05745904163861201740f0824106de04c41df93fb0582027405395630602367c03c81630345109e8f68bdc884b0b741954345896a208a0f4c8470b921df20adc56f0796056c0f48344848307841208a950482584c184805d14264f6c597930f169e162c2d2891f16410906120961303c20c2402e93db15922bd4200c2d9065716241e687b28483584c120830900ba4f6c52a8243875a0caa120d613076a0904121832b85b249ba12bc9550e7a1722121c30900ba4f6c2c585a5108a46846198dc3017a109a120d6130b16169442887f5061201741208a8127b6342c52a4241ac26162c2d288510fea0c2402e93db0482307c6858c6e8483162c2d288470f3a59c408a830900ba4f6c5828091076a21443fa884523420a4c120926f1a16097c2858c84848330cc48e81f2842b1a2c01041f3aad600b46e141e78ade284a0bdc15d1879059e8e885190439058e0bd816300d6079a0b1d27529be01ac0bd821d001a41da09fc1e302ce058c319855701aa0f7c03d832f0c42140a068cbf31a1231ca05cc24321d60904750405d810e017401b80b90a921a0a05cc05d0612021c05c813f04a20ef46d1800f006e223205cc037027e02e4007888c81730174184808705c6167c0688761006e04fc7fa81f3042a02e4184808700ba09441de82e301620a3401b94f908fa19b210ac2df13c507ce4bb82df12dd034602e83090a92021a01bc05d0612021c01b80d104560ef41288da314b1034601b874f00ba0c249b08086806f08ac02e83bd0612021c1288da30b3e0c24043805d0a921d8409f81f3006e13dc0ab81751f0100de0f9859f0612021c02e85490ec200dc0688d6920720854290889481a300dc02e822b0612021c17183bd04a202c41468665050e182c04481f30b3e15243b082570b024de42f8832b01a1095eb098215884a394a01bc05d0612021c0f98549042a35a401b421580ba08ac184808705c60ef412880b1051a199420081f30a921194a7c86bd006e4de4095825683e707cc32e40d188763ab429980d129f21e1435e8733042a12020f9c309010e0174171859f0a921d847fa82df03e5197602e8309010e152409f8ac88c6b1d144e845e9aad21faa2ddc56b13a90af615e8fea89af1a6c60f405d80ba0c243258086897f017c07c4037928e00da213c5a5108e1e74582808b05d603da15fc3090b76021a02ec05d0456278c02e822b1032017409f80cb06ea161c11589d1057e1fe21bac22b12f10176211805c857f468426b405d8612021c02e874f14b20edc9f841f3827e2bc20a7c4b71395017602e89e300ba04fc0a78af118f22a0411c8c84829f04fc02e8af10b162a045a58e410f521e7440684eb03e631ba02ec13f00ba223402e813f12f2279c1ba83d9146501760a7805d150615bc6c5405d857e053c02e856f112a14ec523405d87b2381c02e42bf829e0afc5098b210ade564215fc14f057e162c32e84bf1506043c2b7847f09d50afe32e8521097e043c15f856f2cc2291c25b89fa857f17a43cd8634829f04fc0a782bf15cd053e36385890d86053c2be84271369053e2c4813f029d1b263ce88471b922b7a361c13f0d861d040a7857d15fe26d20a7c8e10b4a211c3ce814e8d8f04fc57a46c3a9f20074184808708c210f42cc822501b212ba05cc0b9137911f62c589c3087a082423e85b9137511962328bd717aa2f7c2b58a7c88cb377cac887af0ad6224460d8d091841095e2c5825717aa2f7c6e486c31089095e2c581551bbe46844228dc91842526c33d8461087a166406f84ae819708ac00789d88113095c06584650142022233cca7923da291a31ad6711ca625a228cc6350a310af67eb96352c36088499f8fc085770af415d94cf01f11246698867909211b0648b8c0c8d432a0c3aa8a548d371d546394683a1ce279a33ccf951a6102361e6808c8ce756044234667a8be1734214941e8c8b1c5467146238e460cca2e6d63728bd16f62e689c28a07140ca8444eb876a15bc0e044dda1ee137434d86a122f513768bf86ab22f9126e06a83df036e0b8c12883bd0ce602c49b7895a88030b8c12883bd198504fe18481e1010f021c09f840116162062214c5d30b9e1c22200c055003e04fc1bdc79312f10dd62b7896885ef1bcc3448142827f0154043822b086e007c09f82f7118a13dc0ba836d0e9e0edc1ba840307260dec37c857d2cda54bc6b093d686f7055c7ba84f70b3e14ca1bac4f702ea0db455e8159157a52fc37742f78456233c1ea815719961eac3cb93df101615bc6dd8d29096e01d40c6836118050b462be846101a603342eb8429002d0aa66698e38827f007c043843705a20f543638ccb0f5e22442b5856f09ee0bdc15488c5027e0dae523853b15050aa627b8d6905522a0a17bcc7329c62fca168c055057e007a09fc6f90eb60db41db9221027e497419983930606100476a93a70b9e1c2439942bf957a14ec57a414f93fe2b7c4068a94810f021c0a78d93010e007c3c9808702ef01544bc414f810e270205cc9a929c6270a043c0870d26007c27b843700aa08ac23580b9029e)))) (q (q (ReplayFast.packedGroup 6 0x1c432e8b1080a709142c585a510a21fd4423879d07964db494e84d502fa52cc0294245820201c4200864f048a2a4c56c8da10f3a1fb44698aba862315bc2b689f4848b040454a864f00e204042008095126e1fcc40d8acd0b51079e3f6883503ee09a2091c15b0622048c0f3856f1501079e091824503cd0c9642887f511a10916091856f0cca1af42d484b714c20f2ca5987eb096e467416e93ff0cf62f8452d83f31479048e2c584d50b4a048c24180710d862c42091c58b0b4a21443fa88470f3a0f2c9b6929d02fa342c029c48300a601c470d88d7231e595401780fd024601fc1224311820223840ad810115e20c44080832505ba1a94b378a96864b0404195810115e90c46188856f0c9d0c462d488510fea211c3ce857d020201c428c8325084a0eac8c79655011647a41068fbf06221ec41f782dd152d14660808071155a24dc549415b82b6307c0ad85470b16250c28c454782022b2228cc5a5108e1e740388a552b122e9a120d357290223fa0adc2410796151c2b783af0a321a6c37b86fb02b6129457d415b8df60a4c0ad8b1a8df715bc090836310b91bde5a086ef8ade1bae2c5847f2b111b7e0d88aa902b70ebc469815b0fd515061b18c3884bf0ebc2b783cb0b1606c403884b90a824db42d28355029a2114423879d0382070c087830d0622097c0d487dd1d6e359228cca6f0a8d05ee1ab817a88f307dc167851908f21de22a3ca132c26151c2c585a48a8f1af42a346d185be4b22363c48300e228d451788cb14051b0e1e5807110a21fd4a9f82d905be2c4235ec8510fea24da200caad150e2aac04a89ec8483040420082408d3701c4589466580e228da327c10113fd190608085f180e22aba2e4d589183d100608088a908022bd467b88470a931e74ac48ade880304044f484011401151e2c580711462280c51c8dc9075a247c51444838796162c1d58363119910964f48a01084a27f2192c071155a2a1c2128ab0861f0d8c6eb424180e222a454384011561057e17c83572b3504fea4a8054825b0ec439e83cd0c824c1c3d841118792193a080c101164203fc0808111025a04fc0f08bed16b60f5c3c48c030ee22f7209fc56f0e7a078402a8b5b1b361fb4187808b14ed04b60af8379148d044660381018202044409685f1027e09041ab8549168504fe0af837916b22832096c0ff020204442c4824107a6057c297812d035e04fc0f083250fc2222c3a486ff24fe1722192cb59170904fe2b781af07a60d5c2a48aa9064a34d40458b7701aa04fc079412d8202057c1bc8b5914f10446080811116b22d12088c15f020204b4088884909061dc4619411182be04040968071022203fc1e383571a6a3182096c37916b229ea088c055063e2f1a080c15f06f2040414980550222342444987f5025a234c6538b2e825b0444684888b0e7a057c1bc81010526015417c83cf0762570430581af025a1dc452a412d82be0de408083cf0526015417c81111a12222c39e95c1035e0ec430580ff194e2412088cb4f02be0de408080ff025a120c3b881111865120e149805507620be41e780ff0cca329c2b781af183230c404b8655096a23fc44787c30a8e120a332c1af05260f8c16787cd156504b61bc8a82820321240f080ff0202090468488930fea234c096877116d504b64248d0911261fd412088d303c2329c096465da96636845db464f859e12e22f8cb431abe2cba124c3ab049104b65b6812d16d1057e19e815e8b9330942f88c58858f0f241e68a2682bf17240f0815f194e2d6416345498b1251141e28540858f06bc02a80ff058e319c5f78b3d16fa2aa460d42c7835e0b1c2a48c20858f0b1c3108b1b16ae382c5f346219a12465446945c983c201540af8a75148217245ac8a6c8b93342444987f511a61882163cb4117ea315c1e383571a69057e2b581e100aa057cac4879d0fda211c07f82c70ad617221f5c36307d5172602a88d319ee229a0afcca703c203fc5ac85c914a2287c506815f14c915260f08b6317aa1524a724621994e293a305c2cf04930d5c12442c7994e0b1a2f8cb8516860f5c3b8878918f10b1e03882c70be21cf430581e119562d641e28c1316522d946ea8bd68c170154a488ba08be30b1c5ac8c26858f06bc2c384c318661cf412081211c0205343688bd3162e4d5c3cd879f0f3a1f944158847058e16822e4c24101ae32ac70083c5029a17242f887bd14ee022c3688a05142e28ec0fb86cc8be3467441788ef1b8a19ec32745c98b0e29ac50a8a4914ae289c1ab8d910fe6206c46e8a608a932c9c3f08bd489d32bc425a8ada81772f64b4a91d90175120624085a08483078402a416388c21a2427492f5092504c60ae86d080e301c4098830902c6015402e95ff156a23820ffc84710a21e743fa8d9b2c4501c61848163003e07fc02a8131048201c42c385a510a21fd46cd8ac880e304c4184816300aa07fc02e877100e10906098830902c6015454a413186120174120948d02610efe61994e317b904c6184805d048204c41df816303fe0f541b7936d029a4fec604809d014e0b041808b5284830c2402e824111da584a120c30902c607fc00f82410a920f542c3936d0b4a057442887f51b362f722a4c30900ba1dc41848163003e161c2d288470f3a07fc1ea936d02ba090402e8a471b4206ec6308d7b17d5) (ReplayFast.packedGroup 6 0x152003c007002600fc3b8852f1696125c599403f800e1dc40388013007e2ec4003852f056607dc1b88fb906b22f8a01fc03f0202004c038852f0566592c5e5856f0b1612dc2d38091179d00fe009807101fa08349a39333007d03f600380131ac604040388a3715020dc40d880fd15050406234839102022bc21c8c0070026358c080807106e214bc1a288e1155e0e44173812388ee2a92009c013167e048c234c771000d048e0098b4b0026048c2c58469000e0dc41dd93fd27be11e459c84b50ad616843128b0288f3004c5a744698026048c34d86ef1425048e009812288cb07dc5e04427884e3b8c1328ed2884f421437190f4868b4d1c75b81ac86232ea421b8baf13422eca048c5d5012103f652381f705b603f41ac82e720bd09163ce84c483e735bc9f94013800e1dc400940838b1619cc2d24013802614a4003837101064f7c1a28071070a536c0f9867503ee42148358359180631345f641f38cea344c89490850446430207eca4715d62892041c0fd002614a4003837100e2020c17394db03ee57e49a28fc0810703f40098529000e0dc403881f71aa2020c7e040fd80e203f43204013800e1dc40098245190a31e463781311805004e0f98655000e004c188846b0cea01c41c281f71f89091600981f3000e0404b48834504890c46038810103e62abc0098007068a0c4421b434587760cae1b893fc862301c41ea8bcb0f122f3a187c58715cd09162358af509d22bc449e8aa483e7001c0f993df048a316400393df18aa001c9ef8bed02623182122c00703e64f7c12242fd85ce4a9a0f9c0070ee2004e00981f301a3162cb09829b0b4a2114423919d0f3a56240688c64853729e45238a83026229ca0f9c01300e2584c5cd8bc517962ec40ae84b70cad03f651b8bcb03e62f3a009c10115a2584c5789691096e1202003c0130a5203f40038df71819004e003810100262b22121d1a1084d03f600380fd182d001e17e829b0486001c599856d00e249dc2c584b10b4e21443fa830e85fb01c40038b128537001c07e8b388487040454a8007800e090c003810100e22abc49b87f310362b440bdc4b10b5104b62c4812c8267205c4148542800f05ec07e800701ca03f4080832b15b503960998db12502010407242438ada090a12fc3c7287105ee14d800703960e241d680fd00e2097c0d8817b11820bf463e8bc517f2234c55487eb170a0bacaa742fd875a0bf20bdc25f0202001c29781cb071a0e24b4880fd00e20d140bd856d08ca23e20bdc3ad02f6538c188942316b505ee5e7817b180d1196a718bec868b167c3b0903884bf0404038825e853703f414d832ba87a090a188c3cb075a129217ecc59117631e214dc10100e20a6c2328ae684bf11f412f88928537214412fc7f5075a2bd455783cd05b2597a0ffc1f7155d04b61e688cc81fb014c00340e3a62a2d4c0794053ab9a339c05a400781c604b407e812d01c6001c0ff8053186602f40388dc30f521e742e48ba683ff04040718ac8839f162c2b7892b0b4e0f54423879d039d07ee1ec83d516d9073e21b958916c5056e8b6913d08f63bc2096ca5501c7038c003812d0b1602f41e581d723421fac91683af01b20d8c1e591a10fd60fb41698436825b048c08080e3025a001c06c8aa51c162b6a096c101152a0404071812d0be21e3c1d7856f02b62a44b488a9b2429056e2a4832a825b036400340e3800e193c2c580bd0796075c8d087eb01b2284c6cd8a24800f001c0718a5501fb2cbc2b78101286e305c23f8da081c704040ad80071592014e5488013877e3092003c01301c6056c02980fd025a120c0e78e0b075e15b40d8817d03ce12c446f8006839f382c5a7412d944a04b40e7812d075615b450a8a090962079eaf692c9053622f20e7c3ab0ada0b3c23c92c8825b15b40388a2d140612c41d682cf259103f630b80fd0ade073c21b8af916f61b7c5aa40fd8c2e121450d4053802604043c780e3062203f409683af00a6382c54b8a8d0b1212c41a24053886e2a9c5428a9d0b1212c4029412d862227cc4f489eb140212c40ff965681fb04040388a9f13ea2aac5478add035e1cf45598ab6817f02fc340867f05fa07ea029c5a7108e21443fa879d2caa463c0d78da1025a2b72009c05301c60bac011868b13ba12a400984690c6e387a071c15b01c603f40f383af0ade04043c78483094a14bc0388bcf04be2d3a241c52f086e097c58141e782b603f45488a8314f2538c52340fd8202038c0ad80fd0f1e2a44b48856f03cd0d160808a9b242d079e0808a9b0f6503f62be810100e227b44f489eb07560b3c12781e71b35038e325805380a630bc07e846b01c6120c029851909d60d1461744eb8b1615bc2d288470f3a01c446d8b0915ee22dc86f83d5005e219c9b680bf193d0d16241851903e6014c61941f38b1615bc2d28d7b0121038e28c856f0906162c02985a5108e1e7407181f3165a368460a41f381c603f628c8053165e0d1460b4091908a4684ab588470f3a15bc1da84eb160a024407e40e382b6014c24185190ade162c2d285c501c6140a07ec0fd234206c40f5c73d07b207ac0f9451980a62952241c10100a62b22212d1ed17c510062e58c0286571fb44c4424582022b6a091c1011529014e091815b2c2e09141e5858b0b4a211c428879d0fea014c363922d06c6)) (q (ReplayFast.packedGroup 6 0x162c2d3884b102600646398c8518c2107427a40199256326c35b86ff0cf636d400c80d1086d026e009858b000615bc008800705da169c423879d07720dc41ff83c5125602f41608ce101e101fe009858b0022001c17683b906e20ffc1ca809f078a0e4c3b8832b000615bc297829b005e05340ea87a923421e7442285a7007e0c4445b808b060e0a1a01fc4b1096e3172017c1a7035601e409b40138022001c17683b90ee20cac9cb80030ade048a008c007005e097c001817b002200bc00382e3007e192c2cf87611866001c128858b0ade026c2d38013108a0e2460f8c17181a46840619611083a14a48a4403f800e00bc12f803e805f001c01781250022000c619856f16d635ec617402f80fe00fc008800302f600bc294961d0b320f642c5856f0b4e073c35b8845017a19ec41e8d58805f00440bd858b005e000a04dc7fd182a12c4605403f807e01fe0088c32807f000c0bd80110b1600fc5e88c170ade211422d85a6807f162c017c56f0b4a0f6442291a10a160752008c17b000e0044017825f0c960a4c2c580030ade00fc04d807f0906169c4aa877c80ff162c39e807f1aaa37aa04dcc73075e162c62a8d5507022fca01fc64b0526000c1d7858b0ade00fc04d848312a61df42d3409b8526000c2c5856f0e7a169403fc3cb075e06bc0f4403f8b162fc46298c3f18e20e04205402f800e00440bd825f0c9600bc4c98254805f092c3d28c5c8023001c017812508d605ec2c58003037a004401f84b718522dc201fc003075e15bc5c7847b19090046001803f002100be0bd802f00fe026c43c8c608137000c2b783af08f501fe5b884b116f100be001858b0ade169c662807f05a600ba03fc58b0ade169c1e583af1c1a071c21b81e7179d00be423879d231e10dc0908b7e80230f2c1d7858b0ade06bcaf685a7108a211c8d0879d0b5659548c7807f005e026c3c18257002109565658002849714bc2c580030ade169c422884710a246843ce87f50b56463c14e922c82f7092c564800302f60b2c00382f105c6092c12a856f08ee0b1a12ac3af0ade3b6457a424b8272001a0bdc17b000e07e4564417b800e092c12f82550006001c125864b03f215bc146853d0b12192456e8af315a605ec423879d102e5954ac484850116523c558428d800e092c32581f909d2000c06c82510ade167c2d38845108e21448ce879d0fea5954045876115ea0f3435b8c9b082e19ec37f83550586183c1c4828725fe546c23e4255800e092c12f800703f236a4003824b0c9607e4001856f1c1a13a42d388510fea0954578424b800e07e4564828d000e07e4001824b11620bfc0018aa515e20f2416b84b885ff161c00f8aa515e22b7c55783c905ae3aea125c003000e0a3405883a103f22444092830f04950b1e5038aa284972a945688af1096e092a146c00703f20a34564429b877a32ca146c00703f22bd43c78aa515b6162456880030ade12c4169967684ab2c8c557424b875e15bc2348af08437244c5b683cf17bd071e1d788510fea0faa09cc2a1015229da009c5890ade086a001c00700260bc40018131804a5032092c66b15ae22c2051c3ab05a64f32001c0130ee22954009800705e207e432580031506028c52f8a2509620b4c7f440a3ac2e286c2f7847b13e9000e33588bf090222c40588fc923fe000c09c852f2ce5024633588bf090202c42e14013800e024417683b901462a04048800707720bb400980a3804a02b40e388ad01e20494025404f85da47541ca8da68097027c2384013948e001c048801306e20bb402580a305aa0d6410894bf2125012e0518a24802728dc523800701220bb41b883b907fe0e4c65980a3009e007c09884b50ada10dc009829b140219f40254131948e024405184370496024400383b905da0dc41ff839304aa29ac517801f196604c45314255800e024417683b906e20ffc1ca839301620a3414380fb2b2e013c659829a8497001c00983b905da27b48cd83931966198c4f940a3800e02441dc832a812302445da800681232954540824b075602442c580a3144a20c454140a3800e092c04880a304be585a051c25507561b42048c2ff000e0b1c4ff80ff03f22d6404882cb096a028a17fc007078227fa125ca8104960c942b684b5146e0bfc027849685ff162c6aa88450ada12d400382e3233a4684af680bd150622f46b5867b05fe19e2192ca37064a10dc0278462892f162c2d38845234219e2231c007077a167c3b085f72c26118a192c00714d2097e05884968497001c00989fe8147001c00983ab0612028c1e080910ada0c9453d8a43143e22bc12f824b0fd50c962c383250b41024600380a3002629940488a6b1a1228fa24bc2e325dd122e167877885d31d446bd420785d2081a242c5710edd0fd61d9957e81874c64061439b87960fd2191c39b064500a62c680288907122c4dc41018012040212fc3ab04bd039667380e4843f0f3c10f4277800209da240c4992bd511fe3ad89f083f70f2c0fd404f89ee013a129c0d3149900fe12d803e806f05f401b40878612021a02ec30900b9007e184801e813f027c129422b82fa08aa23dc3c9094911e61e7886288d31d5c40a404da57e01321c8c5211a5906ce16781b287031d5448f4101801a0e0207ec2cf0e19024600383c114360b5c1d588930fea097c51f40138782) (q (ReplayFast.packedGroup 6 0x20ac26d815b0932318420e86c082b7135c02786a1010a1d545e78383031631840ad80ff1cb9056e1e58bfc810b13dc3a781bd12920214458864b02b500166e68005024e058ca3880e282b7056c72e81a904861e6a0d4c4f70b0e056c72e804f0d4202140de8383261e0c2421b856f160a022c0e0810f0009050e166824f06de161c07a8143017a075c3d487ad106a1f2c0e382a306661c8cb0341438986161c0d4814d03aa54343d487ab0dfe20a43ba87351b8a1ba422284d8800b07ec1b7874f039e373419986890de6050c1b783330de61a2400280ed0e4612a4367949f1a4d073e166824f034603cc0a680bd03aa1ea43d688350f96071c151820f29c100161b78907035a3ff499e807901da0014111823d1fae480481741c783ea4c24ac6826a837b02145d38499070606f426b852f03871264159964a837b021424c8383174e013c350815b1cba15bc2c384f709865624090879b0f3e1e748d0882b108e30cc26d85a31b8602f424081f70d8200142298e3c810b013c3508c17010a38340bb8da1070605ee26b86c10c1a12c449241778f3a211c02786a10ade161c0bb4085809e1a840ad8e5d174e06f426b818b1942161c325852f05e207ec5b5817b0ade168c422884723421e740eb81c3017a022c87480f5010a0a5c03c868723c242da0dec56f035e161c261958902421e6c3cf879d1056211c61984db0b461cf43db418b809e1a842b78587070636843ce8189908e05de0bd85a282b703fc1528c17174e05dc0ee815b02f712c4360415b8a5e056c5d34177982e013c35084f709ae07741c1802318662dac39e83d7049e0fe45ee415f822e046c5274111a3da05740d883ab07e60d5c17c8478821b05643b540a7942607dc51b404f8b3e029c02793df029503860ab8b8f185e2f2c07083650756043c23993790f9d03866178ded1795032644e911b24bd013e02780a704562062027c0a701c21d3c52c82b927be4f840278371270613241c983c507ba19d4ab382cb119e0e140d880c90ea22f3c6038b4f076207dc17c824f0caa07ca064c1b1190a300c5e58b4b0e7a1c040ae835907f9029e07084f7014e021c08680af27be160424c86830706044431e927708be0d9416782e108e61fb43f78e5d10521e5c0648351113a135c1c4810f0ad6130c26d818b083605340ef8492822303840538087021a4f7c5d3849907061a0c27b8111019239740d881fb19961ea409fcc3316d61f845ee411181c2029c043810d27be2e9c341874f09ae4eac08d827f1cba07ec0f2410d8456029c3a7868305e61acc4bc89b302ba13dc0ba847f01c2021c1c28407021a1cbca5f9228821b3e5c7c38221046e3e4c9618e38814f014c053875511f23184070845f07921dc436084b10222043472e81238f4e301a088c0e1014e117c3b88755027e0e0c1678bcf02220de472e83f3180d0446053877101c20e0c3aa8c610d82135c20e8bcf09620442053c0530ee2305c27b86c10962048c9fd91b51ad204341b79639013a029c26b8e5d083a44ec6198bdd0a161c047d191411c321c3c6d641238ee2305c36084b1174e048c8ed852f02b70e0c159939e8247048c09fc02505e25032091c771182e1b0426b841d174e12c407083830223044498c900a822307dc7df820d26863adc9f4934502b642bc1198e8e81c31d3c43984f714b2008e01180d90d165a12038c00301a201544d28013093601c2068cca7000627044f386211365004600880d1006e004c08893df174e044400880d101c200dc0098587155e2f3c0ab968b14fa526c3d591a10a6e19ec3ba87eb09fa57c421a8b131b3612a406c84368223004406880e1006e2abc51b8239179d038600980d1027d03261a88389113a02bc06440d18022004c09193df02be026c088801302464f7c008853b17ba0044009812302be026c07082eb0612138454a848103fe0b64068415f8026048c9ef801102be04440af801302464f7c00885870e7a05dc5b58ac907ae06c40ab8e070c3214dc3d487ab234257c43cb8775108a2cbc60684fd0b525704226818d061a06220bbc01102be004c091858106120eac2708919154a1fb4af88835152a0b3c12781ff04d1057e0788123802243541b541119866138457a401180060044653837a8023000c02e8011134903462a090630e5a419a008c01100060dea065c00312d10046078801081370bac06a83968023000c27b809b0022078a04dc09b05e2048c001805d002612040fb8fcd0d8a4ae204dc00313ce032c09180030136258c4c881af01a1026e06581230b0e000c3108961022213dc001809a8247000c4c0898d0c4225fa065c0cb002503c613f801281a326a456185bc819702c44db40138006032c009800304561e4a067c0031381030e1d588308137265c4c8899b0c42263a00cc00312f1004e001822b12f2329c00981e1000608ac0bb822b001e3804008c14d0021004e0018374802326cc4f389c102be2762003c0cf097e4c8a001c007000615bc00882ed07720dc41ff83c5003202c400980f7017a219a03fc0b101f500fe2be82ed07720dc41ff839305360e5405882870a6a118400683a68033001c00883b90ee20cac00c8483007e30ec5b889a11895006603f80130022001c176809f07720dc41ff83c50ee20cac001856f037a026c039807900f64b0c00b8019189e) (ReplayFast.packedGroup 6 0x464c11540a59b92166405240a7800a23c2050c00510fd02061e580050fcd01de00280031349013e01b8ba6803f00149ef8012800f1e7445b4005809e1d3c0408407009e001c03b8005003d0206027800700ee0db44d7401f85ce007c4d7400f80f603b40714007861201dc027800f27be202c040881925761e6c8d087d50cee01dc003804f1bbe233c18f83dd0b360ae4a6081fc8103013c003807706121d3c9c183710a520bb417383450572536caef8c031a5212dc6a0400f80ee001c027874f001e13249c183710a520bb417383450cea536ca708d2701de347a03bc04f000e1dc4007805d00ee1264589804f05e6001c3b8800f00ba120403b874f080e0d549ef8a370ade269404080a72ce10206003804f0ee2003c9ef805d090201dc040874f09320bcc2038123134a28dc087811908ca148408092dd042d020602e89a5146e02847e081190a422f0203bc077009e1dc402e8007001e12049ef82f301020d9c95d8117014f1e7c3cb805d014e0514290818f00e6085a053cf331e6a08dc0c740a19f823ccc29081448103001c0278771001e017424c89b313160be41ac81f707ea03944ea4077800e013c3b8800f00ba12049ef874f0932029c17984071f6e3f04091810d0e5e0f6c15d86d6800f001442d8005009e1dc44ec822b27be29e402e8bc525761e6c8d08081000a013c3b889d904564f7c53c805d178a001c24c8895040e01dc5fc4007800a013c3b889d904564f7c53c92bb0f3646840038081ad22261c573400785261d3c002804f0ee22764115805d09320bcc003840723f212040914077991e2bf2027ca590c96013c35080770d06001400f80a125761e7c3cb811706ce063c03a86c0809f01dc027800f000a007c24c8383014212040fb808101cb14847e04081800a007c0278077001e12641c180a103ee1a0c2408581015e135c08d80b523d21b0401d80451ce501de07287551722013c03b82f101ca14a4a5a8755180e0b4c108909680ef001400f80a101ca1d545c8838301ca013c002801f0a5252d40408651059e1d5460386a100ee08440fb81af0566355c55940778d4201dc26b40818eaa001400f80811cba028422f8c07070606c455982111a2d03963a7804f0a52001400f80a116d62f7407a82f10932305c07286a116b250dc2cc846f0d8212c464584d7098e08244a685e10e0a1bc49228391129e016468d80fa81cb001400f8499009e14a40728d791166135c2a6854b085a1b0420e8d47042242c207ac04f000a007c294838301ea0284240964a81eb001400f80a107060ec45b5824f0436305c07a86a1035e36846198bdd0f361cf49ac40f5abf6305c1c18005003e02840278081286e39740d8813f0311013e0028339184900160a180050e9e03d417383db097a26bc3a7814301ea058c1739383000a013c40c880b119e055c2b785c082c70f6c1739363071a23ea0a1c143010e00144d78005009e202c2b7814310320ae407a8c95194e233a0a1c16301ea050c21b80550e9e4e0c1768751000a013c2c3880b15ea2f3c6038b4f0ade07c41ea91ed09921eb40dd87cb0b461a8c289414381ea058c3a88005194e0ae457a8143180d058e07a800502c610dc02a874f27060bb41b88005009e13dc40588cf17960edca0588ed072618e433386e91806130c1ea856f02ba47b4a868dbb0f521eb43d587010f3a20a43e58775169a2c1426c821f10ae37120b1c1770572058c467417786e221ac15c95df1805058e601814386b2050a07aca59000b00143b882bf000a1dc43a780f5197e1264115864b02ed056e0ab890881eb192c07a410d944a0b3450940f582b600143b882f3009e13dc0ba8163090205dc07a8157021a291c2b785c1173504360ab85871bbe0f441b087ab1bc61e5c3ec818d00ea043421b821129462eca086c36102ae07f41fd8117144d03d64708abd01ea04345574177936625e44d2835907f6050c4cd4163845626cc4bc91ed0f521e7431a415b994e00120a1c3d50409048e15e872f245103d64f489ed13de27ac42c81f713d102e6166821120a10216498815f173d0016002805d010a028631e8ba6810b013c35080050d060214115856f09ee0e1c0118e5d03f64a92042c04f000a1a0c11586a100ba12641c18d8909ae4e6c3cd879d23421fb4042968b06d23974170949508bd021602786a1000a1a0c2b7805d174e04345ee400589ee1d3c0918949024602143aa8005116205ec63040058e9e048c04287550706056c630804f0d420dbc00282f7061213dc011843701fe39741e58587017201e407a879b0f4246843e081d7017a03dc04580a10d9a12b4a4c40f58ade463c582810f01160e6205cc00509ae0e0c042875502b631843a7804f0d42048c07f8e5d07961b042c380b90f3646840eb80bd01f102e6184843705b20f2c1b783af0ade463c582810f011603d40a1892d219a3c3c05c4005870602143aa815b18c2013c350812306de03fc72e8309075e161c27b82eb086e058c03d80ef01da00120b1c1630f3646848f68c0682c70c241758437079615bc1b783af0b0e463c582810f0116073a0adc04f0d4205dc6d04123810a1d540ad849903ba318472e86c10796013c35087550ade12c4091415b82b614bc0428755179e0e0c0c581c318c1056e0428755179e013c350856f09ae24ec26181210f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c1e680bf002201c401b822b000a02945e594b30fd6036c8d0968b17890296052801100e200dc58940bf80e2013c0028037002202fc00f80a524f2021c096835f173502fe2b58bc0809f007c008804f00e1029e230925a810f00440388037179d0046008802180e208ac043805480230014038822b00220f8c1b280210b3e1d84040c89d28b6401a010c011075601c41b2822b00aa001404085892ab619ec0108071006e08ac0be8055014e0f7c06a80c903b5029e00280710102162400889190fe6206c6e480a715bd0206053805501020c7c57a408180220f8c0408c7c814f0014038822b036a029c4888005002201c41d5858b10f613845fc40a780e208ac002801106ca0eac6eb858b014e556c33d87f3103637241e595d5017a13845f08c64814f0014038858b00220d941d581011bad004600f8010814b038c038401180aa01c411580a5000a004410a8c24814b029402a80a7063e3092053c0a500e208ac0da800501c2029456480e500e208ac00283d9185e4eac5198c24814b0394038800521322f72040c07109ee05f4002859f0ec22362038c055000a000c03880810026160405781b503c20364679897317c20b943534081810201c400280ca810303d40678071000a004c00180550102278c043c2150045020600280030b760f340098a3313b101c6002800300e225e400280030f2501560408ca7014a021c05f822b014e16240408055000a4ae433d8ca112422daa05fc0870185029e0438b908143211c428879d0fea4aec48c8a54810f020465380bf010e08ac05083d70b12020402a8005014e4ae41c3867b11de222c44888930f3a206c3fa92bb1b92246452740bf8102329c043822b01420f5c2c4808100aa06dc00280bf0ade435495d8ec30f361e748ce88470bba37246118911183902fe0538081010e08ac05083d700aa001495c867b11de2244449881b0fea246452982131495029e040808704fe08aa043c087194e0202043c0a5010e02841eb85890102015400280a713820eac41892b90cf623bcaad888b06ae1e744d88969070e56244ea40a7800a004a052c081000a03c2050c081194e03d40408055000a028454192bb0f3a1fb42ec8c32814303d4115827f0101021e0028002810302045528081000a000c0438aaf0142029c0528081000a004c06d800513fe435457340a1800a000c0438081155e029c0508081000a004c06d80bf00222b9a05fc589017e0eac4188af0817f007c56440a7814a028404080050006021c05389ff155e162400286c92575029e05280a1010200140018087155e007c1eb85891776029c56440a581020066002801881432bd4040c081086e001407e80bf0102029407e810d144a001400980db01fa0294040801f170a10dc002801109c202845b484b716bd04364be83d90b16289421b801f014e2daa07ec081018700140018998814b2e44040c0050006021c04080c301fa029400281230022004c08680db178902fe2b780be8247001400880cb8026000c06d89d8814b020406180fd000a000c04380cb000a0044009858b021a2f140528bc0821b15bc00280be8197001400180ca81fb03f42b780050006021c0868dab1796175425b8bb0821b001412240fd8ade001400189e3029e1752065c56f000a275437589a4818702042b780050006021c4f38bcf017f0ecc08b8082810302040028013017e030c00880e7000a004c008858b14e6029453c40c3800a02fc04080130196030c073ca7901b724440dc83a505a217d2061c0050186055ca4d867d1501032eb0982e91501030e00280ca817f2a0c040c0050006021c04080db018606d40028013015e039c00f801101c216041ea858b036257c49708911168649dc329893f178a122c1b28c3d2ab657540d980fd02a602fa073c0050022004c001891113b103864888c248187020406d80e7000a000c04380c301c2004c2c080af036a162c97089110ca604341d5883118f104365e18bad096e14e2073c005036a004c0738911003e3092073c0cf01c30014009801f0b16000c0438157293619f407040a78756029a06dc58b07aa001404080e70006021c0868123027e004caf8859912721fac6cd80db162504fe00280110026000c04395f124ee05a40538bc48247001400180e7021a004400989d92be216644c589390f7504360028011003e30942c580050026166460f89390b71039e002801f0b16000c04380e70246030c086813f1796001400180870bba224440d8dc9178104fe00283d50b16004c1d583652ab654e4aea410d827e2ef40868bc2827f162c00283ab06ca20c43818dc918c5030e002858b0006278c06180768247007c61793ab05d1033e002801f019d039e002800301ce048c53e84e102ae15aca4d867d177d048e002800302460eac4d241238b16001441889d30ad611ea073c005024629f4522856b0f5e22440734123937e26ec086c56b05d102060da800500260204008868d0219020600f81b5000a000c04380130102043461980f5024624445e34123800a004c0da80db0fe6206c488800518f6084c623410d800a000c04380e501ea2f3c002858b01b604063f9881b1b9231ca07ac0050006279a040c0050006039407a89a7179a020425b8bb281eb0f54002800309c20eac4f282d707da1fcc4e6881b0425039600f8c3281c7) (ReplayFast.packedGroup 6 0x1d3c014409781aa025c4e040d581aa0384617409780062f74619870107a2002c6158283012d0356001800b185614c406a874f077d035600189c1181a30ac4808e5127c6307c60b8a5501aa12cc20e87692015025e2958c1e8017038c04b800b183d025e001814d185616540728c250b6238040738ac9185e055c07089c08017000c60684d500162954615859501ca4ef42d88c1701ce025c583841d185e44ec7d280e11c32000c4e08119159230ac2ca8c2524ce05cc6808cfd19fe042c05a92cd182d039e0018c0d185615e42bb8c17183e12cc20e8097227503960018c2b1102000c6158593181a4ef460b8c2f0966408a071c0030bda30aa06ac1191e7a33bc05ac1190ae6130c2c781b10d2217ac0df400b8006307c6159399165e002c05a8c17085a107406a93cb185d02d600580b481ab1a4c25986550cea44fa005c00301aa3094004800d001630ac2bd85df0b6604f44418ba7183e04bc4e08c3309822f7206ac003185615ec2c985b1000614946154097800630ac2bc85772616106c2bd8a55182e10ac2169319240e582c2e780090076038c59780971dea387422b80d481c70a2c17191e11cd5038600194151855035689d93191ddd033e39f87410039032e1d7847281930ebc273950e81870e2478540c180c6110a05fc003171502960018c7e814715ec6ed40a18022006600180a10d260064028814b179231dc53f8c830146000c63b8c830b1a0eac34980ff03f2078462d95bd169208b45c540a395da000c5e4803707f62ffa050c003014206bc00c805101462f2463b8c83006e2ffc39e87011c0207e40f0814d16920ff45c540a380062f2463b8aed190631fc39e8023171604445ff40a1800629fc00cc0210a62006405080a3014a2f3c57a93530186301c5c88c6106ae090404b865518e60bbc3a78d3a814b008400c80a10a622f3c404839b18c1028ea0a8c848143008400c85310142028c3a982dd079a2ae445c40a38ea60eb429894150b1a028c2ca8809116a029405f935315b62b7c04b865526ae0d8c13640bf85ba1d4c1248bed17e609045ad40a584b62abc0528d1326a6025c3df8b5081471d4c2988d0b0fd646848ce8dc327fe02f405140a590122ee2050d41518f20eb42989415014216dc3a78af117964d4c601860b171d0286298941517964eec0644019950629e405080bf003227fa050c5310b6e1d3c1e69415146e2a040528531101228941858a6880334d4c00c40218142008463e80c101962d0c09c8ae6819714c43a983af0b2220c45c280d9019621f4171867b161e0d8caad40c1a82a31e2010c021169e02840608021027214c40678bcf075e14c43c785950b6e22d43a78b9118e60b5cad4402181820284298802101a32c1c90e40218a6220240688a950ea616341e683af0a62035406c80cb10fa0b2c15b82af056a008206ac3af10622c0a068c531019e14c40688aaf26f648742b48adb0ea6163439e81af154a2b7ca6384c3111622443f1879d054e4d52068c58d0a62034406783af10622de41d7883106c6023a068c58d075e20c42988b51019f0b8c065d21d01b24bac43e80f900f24c32060c0a1282a030406581391699032e29893bb075e04e49a9941516021afc58f40c1814214c49dd80c1282a2bc4064d41508010306a0a8bca8143028406081391419030606080be818715e492540c1a6a6006409c8a148033006451b40bfa82a2a02050ca7913fe14c4a0a8a3701420f2c5408a830ea6029646887eb233a03649ff80a38cf621f2050d415146e2a045418019944a1d4c00c94c6813724bc015408d85e2016407d40879ace0302041c00315d902060018c8280ef000c5a440719a3201c48b18453228901c622b965a80bb000c59581f7174501569ca8f0c809f000c6244037800656aa010c2c907d9007e0018bc88027000c009401991261fd4051401383ee2c72008c0031855001e00189a2800b03642cc825308c22d7407b4003800a001c001805c800f001c3258054800f007c6538019003e00440028013000e2e9c0a3808c803f001c55780071796006400f8005002215bc1ec8a330025007e00280110ade007c00c8a7d000e2f1200fc00700ed00460038011146d00665e7800780aa0014003801f0e7a162401b81af0ade0ecc2d28845108e1e7495d802105ce013c1e982f90cc21f7433d824d09760062027c005000625b4068831f135900862c480050ade1694423879d2576000c0104037803e001c002801100aa00dc02780710a76020418f89fe8103004444c40718022329c4f74037803e00140098003002200dc038853b0102020c06d961281070014001801f0b1201c400880a10b4902060088a78806f0044523401f800e001402a801f0ade00dc95d879d108e16942c2863315e900de0038005000601544bd80d1063e276a003c005002600440408007010600dcb098a470a76039a01bc00701060014008959114fa00dc5214083800e00140018071802225a2003c58b0362015414980050ade0ecc04185a5023a044c422884700e2001a040c00500060044541856f0766020c08b89e680e346840f5404f800a000c008805512ba034418f8966806f0f640028a19002500864e089b306ae196200fca83002302fc02780710456007c02a80050b3e004404d876106d20202008c021002201c401b8aaf009e)) (q (ReplayFast.packedGroup 6 0xef4198871d02963fd202acfbb04a20364a8482c307121a3c902828880a7008c012809f0a1e01e40178049002e014c06c876100aa016c0cb873b0e724c0c20f94ab0585016eb0180a080ab03642aa855d09a201542e784432481015606c828f044a12ba029c025009200bc0c580a08047027c28781b900f60a840128079005e012400b82f1004602841de84ad1b3e0cb4a9a833103121a242b086430da60f8413a402f802e027c2cc805300f6143c7de84cf00a200bc21e87070a39014e00b94d516b2005c04f816b0166059403d805300a204d4a894053813e02cc03d80a901f50126024859905da0ee400b83ff072a329c04f852900a6069c0d5890b00f212b4017405382d602cc0b2807b01525744a894049994e020c09183b905da005c1ff8393080e4ff404f80490056014c071870101e1014e04f803f002e0bb41dc93fd080e0ffc1c98771072a3454024802b0e9e015497c92c3043218ac027821100b621a416a833b00a5015601f83b905da005c3b8840727fa01547328d0f0e5235b40d681ab1e1a00f477d405585da1dc41dc801707fe0e541c98407007e027c28780550e3a35b4aa8873080ab027c287807b00f2005c17683b927fa101c1ff83930ee20e54024802b083201fc02a820b01d2173c9328f0480ff08443a781270e3e429c108833b00a60b5469c405382220d4c0724049a5b210a43888e65083201e403d820b168e245200bc01700920dbc1b881310141013667d8d030d4a1ad48c14017802e05ac0ca816500b2012407d4017802e01261b78050802f14a402480f901a6005c04684cf0bf603ec056803f034a5a0c029843d1ab5005e024803f013e03ec07c80a9015a034c00b85fb009a189c02985290349014e2678129033e160c486404d809203e406c80fb050a02a404f80d3002e33440b190648093166404f80790a1e4acc0d08fbd099e5044b41851700a20c140b3843d0092058c026959706e236140a58490809b027c2878fbd00f24acc03d84cf1a8a16640d0851700a250441c583052d0610f40248163007e3454012832309e2160c0628d36809307bc322402f813e01ec05992b7013e143c03d80b3007e009401785830092133c03c85fb009a0674b4183290c4e159c24e86d50e221b4a024c529013e01ec059850f099e5a0c8e8803f013e01ec059802f0a1e133cb4181a7004a160c0b180790bf61064000820b0ace014c2e8849d05860122017c523005d01260bd809f0a1e058c024807f0831058e2d78db480ff027c28784cf00f602cc03c85fb004a00fc00095932b2e0a0403f9411025206742c196830ace031624e84dd014901fe1c983ff02c6000c7f14049813e143c267807b016601e42fd8025007e03dc024807f0002565c02994111a8a1b92029c4cf00a501fe04f850f099e01ec05980790bf6009401f828b036e1824a08856300a704a4026819d0b065814b4140498416031201fc09f016201fc03c807b0a1e00fc2e985e1060a06a402480b328221e14026404988c2027c03f850f007e134439f80b100920e8409281a30352159c03c8305036a17842ed80530886495405083b9249a0ffa0d4c50f09a201e418285d300f6152c8f491f70252179437884ee807f0124058803f0cda4ec40d4403f80fe01ec0d180490162014c2e781b323d20e8c8fb840d007e02820dbc38b1c4506d60ca834a8367027c230807f00f615340d980b10092068c2e7820b00a602841dc828706e21ed20d9c43d0a3a18b4731407f809201fa0d4c0b107420c6433680b1035212520d1c049016203ec04f80b10092118403d850f0366068c0da93af0926231c2a68e032c06065c817804f0eca1e1c89b41b5813e02c402480f701a601ec6cf829a8347027c28780b1009203dc1d084a1034615f426591e9074621da0d1c09f0162012407b850f1f7a4c8406c92f9024a118428d84930a9a580c0cb80a5028642fc05bc63f009d0126058809f00a2012409a81270a1e2e92024c05106de014402480ff077a0bb417180b1013e1e8c05b80f3100a49ac03c807b0ab211d205bc05101fe0ef406980ed034602dc13d94a12a2502de02887a3077a02c456b8495016e24ca0c5c011297e048c0a1835d170d0126024827b031501260da8051077a02c404f81bb01e606dc0698049168e367c2a241bb80f201ec076850f095a367c41e960305220cb20dbc2f11afa0b8c17692f902961d842f141b580a202c404f84a301e601e42878fbd2619062e0c580b1013e2b5c24a93b124d603cc07b850f0a363ef4028418b831606ce058945c83534c24574418b81a6027c0288b4715ae02c476f836f1c1d0626181836f10c905ee03c91e082ef33e409c400380062e220b9c003111101460018050808f000c0234169800625d20b1c0032af5054e00195bc829f000cad0414780064eda0a1c0030cbd04fe0018bf6827b000c4a241398006316a097c00314fd04b60018b968247000c5ff411d80063002089c00318d504460018c74821b000c63b410b80062b12080c00313c103f600189de81eb000c59540f180062e0a073c00316cd03960018c8081c7000c5c64087810e549a070c59107960d7c0aa8d0524320ddcaaa40d58b26380406b8cb10b69025e0018c2b0016025c2928c24812f000c61580971592165c27b800b0a6214ac4e08c1f09862c1c2da8bdd1866) (q (ReplayFast.packedGroup 6 0x1e7467c861d18de2b7c6998c7280970da43a783ef0fe21ddc5128a810096297a00dc00101da02b443e88430c5e16dc3a7921d0aa6154400e8809008e4e64077807305e20b8c1658e0100364994328814d19d60fdc2f783ed0fde1e5c1b4818c815b000417882e305da4b0c021404b89661d0a012c01d01f9000600e8001008e202407e4001809648742db880901a20bc417180010e56343c6b6925503464b02000c2e3009648740008025003a1654018956f015a0344a6f832720c902b697c886f24a9012e02780751c95009600080d1013e02b45ca843a800300940bc80d1077a0b8c17680dd000209e41378201063a03cc06b804b03725a2206ec2f105da03742db814b207103761de801d05e20b8c390833507260c04655952b16e605c421f84a681a30074176805127321654018814506e605e2050c33729c1010e3b0814b02863f82012cf3f1c9605fc7ba401d81420bc4171801d004a0424001880918ba0bb406e8c1d181610749cc8a5316d2010ca6d8bdb0422034409b8bca81a304847a587691fa5010e05082f105c6007401281090006202462e82ed01ba30742b88c0b083a4e645298b691846130c0688ac7026e2f2c09084db104e1f5408581ad0356040c0a480430ed241d4748823b221d042e1ea835517b60844ada40dd814200941788c6f0212000c06e80d1024e0b8c00e81090142000c40481a505e23174165810a824f049c05082f1003a00940848003101231749cc8a5d026f0dbc235841d0c1a443c748822f048e08ec858914525fe41d206ec127034a028400193990212009400e82f105c60b2c2c993bd18ba183463780dd14ba288c20e836f29b623f460140dd81ba164c9de8c5d18de042e3bd8af1075e15c4085412785960bb417880250142000c9cc801916b22f2c5408af106fe31ba050c00302120bb400580a1021248742b485b70e9e049c9cc801d05c60b2c1e58137075e042e1f687eb0fda46843ce810a826f1d3c4048a69144a12cc31f868515050416a008a6a81434e6405089ff05960bb408480a1024e20242db874f00160b8c1d78adb154a12cc31f8af5157a19f41ae81050d71049e9cc8109003a0bb416580a10b6e48743a7856915a2002c1e591b907da1fac3f691a10f3a297c085c3cb2caa0704045810f03a603ca084c5310005039e0a380e707aa042a083d189230e1aa48bb4025804a14b40014105a8ae48ba012c0250aee000a012d21d000500862a78ece803b000c07680ef00f601e429885b7037e32dc287801d026e15dc26584ef09da1c8437a81a7085e0424839401d81de03b4001853100f60bc417181b300f603bc001853120e610b407681bf196e143c0dd8103265a04140838127037216dc0d2802505e20b8c17682cb04b60f8413b81bd00421e3c2c985170dfe16bc38587050e0e184c00e887d291619ec1d481c3232e1d1a0e1c3f718c106f6001853105da002a0ddc0ed000614c403c80ef037a069c03d81bf196e02cc0dd41bf8a9e4ca20dec5310b6e01e438a8195036e06ee421930d10f906de48d937e83674ebc0d4801b10f9042613e8271034a171407680ef00f60b8c17681b30a9e154c65b850f065e04220d9c27d04e206942e2800301da03bc17182ed249616c42ab855b196e143c084c1092d1106a62bc9577277906969f28002834749949ce94890c022fec190419f86d23baa0cecbcb023629c20ccc3cd1531062616f82db01e9016602c8d4a830b004416b80be81ff0edc2fe40a180521a4c0c28ca71956000c70080ff067a2d641c9838902961d840a98675014206248c04193aaca06b20c4c1930332065c1968eb523de453c22a8449230a4aac8b0417b8e3a59b2014cc4f009e00a433e8e01029a165c0bd81891356011c2bc942b103a271c4e2874d0e02163426193c2831306740c48c4f0ea6013c01483c905ae46f40cf83e90fd62f8c4728b32833f067c0c4419d831206740cfc35f17c50676027939914be06246278753009e00a41e48db7009e165c40e8c408313329c606417b96b205ec02740d596b20342014cca7030a4d4c01480d5033a2e044ca8b6316fa2d5c3a983cd06be342444987f50a7e196c0c48a1c833b165c40e4189a7322bea06ac02926a6490c5bf4029830a00a40ce80d5008e15e4a1540d5812e00a40ce9353033e0354512950f0f3a1fb40c4874f0a7d035606a85b6833f00a40ce857b285506769a98b848053025c0c293531332130c9a98b910ea600a40c4d35316b506165ac817b960e4f4a0b5cb4b00ee2d0c2c6816b2a2e20c4581817b26a62a520bdc75329c62c820b5cb430ea601dca0d898b1ad22cfc26180291641059e3ae93e282cb1d7442a41318b220f64a7981d482530d9408d8eea8223533428a821c81e30b9c05f40e586da001a071c4610b2a213c2f984aa818b173ca3b40a98af24f5a046cb371c620614796407f85523e7a02dcb4f190a1954630405599d22b6a029ca11193a299a024cced191a05fc683403fa002393c0c28f42805f05d40b48f77044e3da2011c01906e5005e33a90ec800701240178023026202841de802303f2000c0248017013e03e407d80d901a602a45a385fb1b3e0cb400082732d11008e17180510092062a001c04900060144171818a8007008c03d802500f200bc0248017007e027c0298d6d00aa028400184ad1b3e) (ReplayFast.packedGroup 6 0x4f8c3ae808f981a313c04a8b3302de04b42c8812901220ebc084875300022f8ca7182df06ba3fd4697808f187a3f8c8e88c37029a361a0b7c10901220ebc096859110622dc2096c10900522b42094c10900522b440278091075e04243a983cd1b8e1ffa04ac12902121d4c0488095187504a60848029079a1d4ca5987eb009e371c5684091809e297c2bd93d3025202440848029009e011c09689708253013c52f8091273215ec4c1921d0a62013a048c04f14be15ec0848029243a14940488ad082130424027888118950426625804f2752062c0278c4b079a14ac0848c451882272c0948ccb02de1ea452f91b9195904265688109009d062e02794151895061e728804682ef3a5c850412d8ea61dfc2334091825a0244027412d86d231140278ccf030e46e2048c18714be0f643a9817700021d3c1d7836918963114665815708e61ea4b1382d30f3a31045b885770a5602444ac812d18761bc440384ee830f4e640bbc36916660eb416c8473188905be5d8857b1bb6043c0cf8c4482bb0464a91939a82772f8c0ba955e826305641af9626825b1534ad7412186c22e4a084c759160e49ea02bc5930196015a009c0130259019e090806701fa0294084864b031504260908067014a042407e810d0c96004402880bf000601dc167814329b63f3a084c123003e0484008803700a2019c07e84f700320cf4041815d0b1e06c417c83ab078e0204084870115121fdc33d87d70fb61db43d78833049a07648dd80bd053e044c05f81cb07120b12090c06701fa1dc40524067826200440908083014a05bc0bb810d00ce020409781230e020ebc0ac83c70c960d3c05f4067821a048c008835f00ce0bac02881431ad2044c04084ff239a528a033c01102fa019c211813b00ee0b6409c8d690226013c2998ec12a85019e086812300220d7c0be801f06e60be404084c12b5a044c33d8c6900ce150403b4177824205c6049808282df04c4090808301021d3c091801106be024c086858d0e02568c1bb819882630484653808282430294090813102461bb400f835b05f205541e88081297a1eac3ec83490286061c491812e8263025c091808102aa0d7c0278075026104860b7874f014a025c091815501021644070949b08420a64090416f8eb602920afc75d02bd05b603c81b482bf0f6c1738405071a0f6c17380d9299e0bf2025c04b0d2e2fa20a4d0fd0d3243fa0a3c79100f904de3a78732824f15e42308614824b0044092810d014a049c04183cb199646843f5814b08b1049e08280a4824b00440498083014a0b7c040814b0b2210840914085810a057c51541179796045c0ce410b8aee3e22083c1070d2a035e34c869f2309027e886911908923a12049c09316b204146538051012e042c052812301fa007c01b82f90756042406b812f035e045c092813902ee15d412e8cb50f361e7c0f0880100ee1d3c3ea87dd0fa202fc04f82950636133438283490dd21b9c0a68393159d049610a8125017e2acc03b410b994e053c04b40d781ae38045d580f68127024c08280a50216048632580be821713ec6538097029e2d6408280a5025e048c07e807706be0b3c69f80c902720e1c08941098e7a020204fc46f0df9024e04f80d7000232ac700839502da05bc0e494cb012504160f08081194e00443498105030a1d4c6ff410580021a4c13340e78002471a06ec1572935023e699808e81a3449406891310d5244ba068d12501a21a7c89640d18d324492065c54d1e2502b692191f6808719a4936899e805f1e44944401d8b2a1ca432380211309006e7bc8e4f02fe3d0a005cf7702fe3d02000c00105e20b8c005801b003a0144a5f802f015a1cbc02140ad803a002c17194bf0036014401782f11e02013c25980a4805f09e413d8203040210bc1fb401d85c652fc005801b00020074480927b0a4a029c178802f1c4a010a053c0ed25d6203c97a4043a9c2349c07790791ada0fda017c27904f61d9a00ec001003a1ca4077872d05c652fc005801b1a4e0c5c8f783f6803b000439682e3297e0074012c7291cbd0076000800b05c652fc396801d003609e413d83f6803b1ca48f78e5e8017000400e82e3016252fc00585951ca247ac6c1872d0e5200bc13d8e5e8017002c012402f88c203b401d922300f9002e17194bf0162000402180ad05c652fc8c980b10016000400e82f105da0b2c02883bd025e032c56b857d04f633548f484e509c6137c78e8333073e1cbc396814b014e00bc7e640cb81ce00441b083af07ce1fb43ce950f022502b617194bf0162000409180439ca2360c396827b0e52349a00dc13900021494176801d008e1b7400582e3059605d400d8139273252fc0218be9147e032c55b4043803a002c0ba801b00020b8c1769399008e012c0ba86dd1ed2010c1088a9f14362ddc08c8eea80971a5c0aa8ad480873da4108852b16e9006e00e804700160b8c1768b6117a62b040aa8211297e3da2005c2e31c024fac17882ed008600741718e0127d6035c2ce80010a4a446c58392890b6a03cc394872d04f2397a000c2ed0016000407680ad10fa19ec2db874f0b2a00c44049399003a0bc417182cb0036012c2f78c5d11ee0fb43f587ed233a1e7406889f5020a286a068c78d008d012e2db874f1012011c2ca803100960da41f787ed0f3a543c3a783ef0fda)))) (q (q (ReplayFast.packedGroup 6 0x22e81281c72015012e2c991f2805314a43e2401d809600b400e875d0042000458c93e31ca249ec0538029247a03ac17985b70a5619d4173808b24ca10aa045c3f718b9012e00082f3003a00b43ae85b70a562c64728927b0cea317492a8bfb0f8a0fda014c62f0946110cb4a80f2803b00b43ae8e510052007433e82f3000219d40458ca7005a1d7448093e324f62c64aa385b7014e012c1db836d2c72100c1c98853020204a406b930d1185040639185cc81af00b417394bf0eba49ec58c80a71a39012e0238675028a035c3978175003631340728a69009615fc79840d78cea00fc689807506ce3a143568e8c803b0bcc000867500b6035c016875d05ce49ec58c95470b6e029c02380e500ea3abc75992650039035e016875d0cf649ec44b9255163219c406b869d020d022e0168b19005a00043ae8ca7011604540148211020206347288ada822b394402a410181ca04541738100822b0bcc1738001018a0ac410c90b8820345b440190ba8117329c016875d00520b9c728927b014e52fcaa38175008e055410880751c6500a617982e7171e0404016875d05ce4f7c1dd934126be022c08795470b6e011c2958b7916fe039403a818d0051040608a82e70202289208ac2e700022c0a080cca705ce00b41da875d1632551c2db852b154a2e144cc8b7f00ea057206ec595030d036e63e8c250ea631e205cc52b275d026e6b0815119221f4a049c0750f2901465788a8107962ae2016c0950136025c04d802d0272048c092835d005a000433a815301261354028836f2c720424889409b8136000407882f3014a0414041809d00ed00b604d800100ee030c041802d01e20bcc052809d8246283c040402d80a20274061808301262ad40978573000201dc1da809b0596025cb0c80b90fda02fc3ce82eb0382595408a811f02460294b0c87eb234204f41ae8081005a55aa061c10500cd02e614980950325027602880fd0172108c04b80fd0126026c165812f06d2027205cc00100ee024c04d80f105e64f7c052812f020a15cc08c80832ce21e6c8ce9401010102769bb950e8127014400080b901260db408988ed0a4203c417980a5020a0b9ca5a80dd020204740b994d6812702e40288001013a044c04980810106026c16589d70fd6036c0238e13002102e60288001012a02e40788051012a0294082809b0002044c47680c281bb048c0418a2101f9030e0868081010603f433e80dc8173044c4768124813b23b4089409b801e019a014c109005204cc408405d872a56640614019803201740d088090bda23aa00cc0b9034a02740ca81a103364c8439284f106de1c6404d8019183629446528ba08173069402e8195034205b4031884d0886173c03d921d0172029c105876282db05b481741c9a01a070c81141a580ba06540d093bb20721c540d2416da03206d480640f59012317205cc079243a032cb01850f019a2b9204ec05d033615ec1f8838b1106068404e80cb02d901761b8805c812313c426392c720f10176001809106de3adc02880b901ea01747db82db0c96029205cc36f003e0dbc0288eb700ee07dc16c8fb681230dbc9618eb700a2048c03b8091017202fa014c45d0051071e22a8028838b114c01441c388a200a20dec44f005106ee22680288373112c01441b7889200a20dac447005106ce2228028835f115c01441a58a4e06da042c0851261035e35180d680b3000402c41a38ea6119a00cc3e30031033e0678cea833f1aec3dc414180022ba2016cd33005a534200ac015028106760069584833302540018125824a03f20c9c00105e9061e00780a482f31814a2c409b81363dd2099c571026505be41c80468293015457841478e4e0742026c04d1a060524681869f0d52440a09dc03d02f1017e02f8146811b06b40bc804680ff01fc0c3808c801b003400a807c809f04ec0b7804e82bb055c0ae407f9d0e01fa04fc09f005101c60388028831b12cc014418b89961e0492041878302060c716416f8d6a34f20a5c3f718ba052c7f790270d6a40ea0a5c14b02cb1aa43558fe88297403c7f6902502871ac4b51413b9fda257c81241358d261d82007c693001e052a072c63f0051003e349874f01ca1d3c203874f00a20db41db80f108061d3c349800706da0e541c982d5076e0a4c082812302860204041867d06860434668813b000201dc28987c90f3a20d40b280fd0a5223b47de95670326044c097810f026a15cc47f83b5038a04e4045800f069905960918081020a2884041413b8e9e4e0c849836101f902160be8084825b1fec0968ed104c63bb2096c26104ca420204fc09f28663a04226910a80eb01d4014412990be00a2084c41d005102563498066812307dc00f408f89be255a027cfe90d3e3fc2014c08f009e0254014809114be05944ce8df8812b02545d881090052024452f804f1b5615d461d875d2b12226c6204095809e02543ae818715a22f8c0aa809506da04a409d4029821204b40b78029176105be027816515a104b63cd91a1025a2f8a014c79b234204a401484251889042604a89ca805302544e58ad1189e042409480290f361f546088be28253013c3ae8e09009d04260278be3021204a2096d4bd189d04a604a89cb06b6024452f83b31882324c622804f0ebe3822084c75f12010256aa3804e805300a46214091809e) (q (ReplayFast.packedGroup 6 0x3f400180770cb6104c3f580bf233a0364028953727fd038604b814f0102030c041800100ce048c349800f0ec2038407e836f000601dc16e94b30bd2435a070c067001e048c06180830b22025c000813308420384a4d8185041e38fa081d0cf0446425a080d63101af000401d80d681eb15e493d874f08c2165412981010bad03ce304843281df130c2af40eb884e254459c4051830e1d8401f813c805b014401640d7808203ea064c001080d00461d5801081270da406b4057845208d482d4055800203ea01fc1890149007600e90da805b04848a1402587124daa011d13b1d3e06dc8a8401d9cf206dc870401782ce005c04b4019815e000408e4017a792000400b80af0239005e00c857b1af200040f6801718b2063408490db05ba2d0a00bc693167a314416e8655031a005a00cd3cb18f100060168595103a007404b8023004a05cc5738055007e015c1e580190046009400e80010596036c049953f0fd6468463e94bd17f1024e0b58b4480af015c01180251789015e02b83cb00320b2c08d836508621fbc3cb818f00ea006202bc023004a319202ac16f00aa0004a8b8019004a008c0498c6480ab00940118a7880a706bc059920722f5008e02b802d2752015c016921d000203ac33a8057206215340758057005a4fd406480230b2605cc00e800105960154029816f00b60f2c9878dfb07d903ae01680571e6d032601680572775008e00e809700ae00b49fa8a8102e6008c578874f01d600641e582cb019231ba011c00102e6015c01682cb004603d2075c02d0aee015ca0940e39c8a070c72640dd9c5e06e471440a381ba028c0e281c31d1103768868e85038e4482051ce81035e444202bc5250059002e812800b0376143480d402f838a403a012c16f004a0bac00c8173000200b4165802f2792015c56f80a30f1e03261b480c8814727fc02bd51706d211ca01fd3cb005900be01693cb004b13dc00c8001005a0b2c012805701c600bc0b7805b01e65a2c0b5857b23420eb43f596190e9e03742da402f805e00b4075852b0002015c0718675003200940ab84f702e6028c0be8f790f222dcc90d803e814700640be8173005a028c760812b1ef2343405d402f805a03ac000805701c619d400c802502ae13dc0be817301de2214079802f1ef103ae02b802d01d603bc44280f30002038c33a903081e7038c02b802509ee0064000816f00b6014cb45816b0f5246843ce87eb1b42068c62e40eb81c60064012815709ee05f40b980f302ea03aa05cc0b91d5503ce07980710c525a047d28faf038a38e2079c0f3005903ae7d58faf037638e2071c01d012e00b402b8423004a006400082cb2d16545c8d087eb2c321d3c72840d18e5e188a02bc2cb00320094000801d00ad02e60dd915a80af025c93b847306be0d945cd4025803a009402b80b9012e05cc557800115e2038c2c68019005a0b2c1e692770ea60d941f487eb27ea4f8c8ce872d0e52531c3a58aa50cf603646ce867501a1038e0b98af4817305cc4ff4057804a00640b98001005a2bc44ff8423110a052456d80ef02e1009627b8173003a00041658025261e05bc071805701720d5407587eb233a2bc423e80ed8ea62bd202bc01906d2000400e930f02e62bc457a8753079a015a075c94b07cd038e00c8001003a4c3c0b9802d0a562b7c0988abc817300640b98001021e046456f86f928e500960b9802515be15cc00c817300020b2c0b78aaf06ca20041be8a9503ee0fd202bc0751bd10096016852b01d9006601680191ca20064081802d00ae15e4000802523d633cc6c185250172221c06280090886186a012c019020611840168057000203ac0778d9d02f2038c15a809b0e5a00920bcc02d0b2a0064075926b01de015c2bc93d70a4a14ac3968729109a5a3a081c461005a165472886cb0d8a360c07584aa80af00b4404801880a301440d981bb1d29014674e81c52271006601680470a6200b49fa8018804701445a540198046015c016804700321cac2db4019805a0074a0a81930032490c0389319244903ce2f687c481db15dc076402380ae011c00e836f0046025a076d21d0059037e3958070814f029c89140bb9c9e40440db901c816707148a340a79d1607148894057808e029c05d8001005a505400e81930a62490ca158551016606ac04680df00ae05e4a7040b3805a06fc00e800101da03bc03d80790c3e21f428780b3056e0abc07981a681bf02343b480708177507401640a7808e00b429881730002029c07781ab01764fd401640a7808e00b429880a701bd03ce25683c30ee5029e01680a72439037e023801d005a50540c9853102e606ac0468bd90206037c0794173805a165c58a817281270da40494173803a07840c9417188d6063407280751d463a8418a8c8680a7014c509865514d105be00e80968117022c724415da02a40b40d99020828f4c6447580fa827703a409d4145839240ba092c125028a403c0d9901a828b070c0dc9008827b19d40a9910481e30a4c07884108273448488681b522310416082813381060554091412f81fa044e00f8113024604bc1ad83b319264e6c086879b23420204a5e8170824b405c80581b52049048675381b722ad047e0b780fc823b15e42ca881d020d045639381471321041e8f48cf3246603ea080c5c51269035e021926d0241) (ReplayFast.packedGroup 6 0x12544a8812d015502a601180ff000203d40b68039227642dc97f862b00c2480496e80a90c8e321c06a80350872352c24a895101572cd459240819e4a3c9c0d98f2880d33dcc0348f7080fb05640aa89f880db042455b406983663dba01dcffb1ffe070c7fb403780ee000412c80ab006e00ec03f844300c601a407c403b80f6037c0a280cb0e22145c050403784b202ac06f92032d02051439585ff006e0364040403784b20004901809d0be64bd433a807b006e5a0401d80470a2201b409d80fb00fa11b46b687368157037c0558729024902ae06f80ab02d9037e06b92b08157067c076407d995201f2040c66f259e1932011c02301023a440d98e9881430004990867101f1020601181bb038a44da038cc5d021231ba01dc0ab0142037c0818081012a03cc01d807081e7020402b80770156010c6b640df810202ac021805700ee35b405080ab0086020406f80f30289037e05580430142582c04081ad01be015a081c04523e103fe03d803a81fb403480c81b3204503d687190e903664372054cfbf036641f2001c0a90005005e00b80028137026c001404b8096000a078c151000503b692b800281cf48f400140e58216000a070c127000503560af8002819f06a400140218042000a065c0cb0005033643e8002818f4ef400140c583da000a061d3e3000502fe3c58002816f213c00140b19ca2000a018c031000502be6ce8002815b365c00140aba6fe000a052c883000502869218002813b487400140958b26000a049c5ad0005024628f8002811314b400140838a56000a040c527000501fe292800280f7165400140798aee000a03bc7590005016e2cb800280b31d7400140578b6e000a027c5b50005010e2bc8002807f14c4001403b800600ec9de8001203222d481181470366403201dc00300764c844408003007616dc3a780cb037e4c8492180d50c524ef403d905500f2058c2d78c870e3a191c287851700b203340a681911c3e344433d903115be526c02d403b80064ef400088b5028e0512013c9e3008600040278003008e11840138d83007603a407a880f247900ee0138043000200ec0018047004e360c03380d9023e00fa01dcfef02ca3fb2013c003008e15e40008653004e015c67991e901f6000c01d8077109e034c056805080ef18bc06740578006011c246807700ae018c07a805080ef011c021848d00024a8c094406b9012000a02ec05100c6015a028c003002a202402891eb00ae03a402e4005800600542ca857900020364002884080bb4c346ce40198032000a02bc0030af247a4074884e80a3000c2bc80010b2a014442780e90aca228c083405180061654031851b039a228a021c003008e16549de87291b7d00fe34980470162045201cd3a9000500de40e8002804b360c001401f892a052a00ac0030b8a1d3c20a4013a4f6000a007c0930085001e56480ed15e1000e0618083001e004c1ed8015000e000c04a81870002007c040812310da0be41ad820f2bcd005600980f1001d001e0038095014a000400a8653009a19ec00181870186041401b4015802603640038001004a0054007836d2bd6500c34780f9299a48a200ac01301b2000407b800100260054923800e802b025400a80c50002004c06c803905864a6c2544039804a0254057803f01560054930848f0026022406c800302fa221c01c860703160674279403f8226000a01cc0d900cd00560038095002900de041949b0101009604a8675000e005605280b72075004e001817d018d000e07e800f06e20254007800300ee048c0618083000e061c0528001013a0b6c07280bf21a24f6c1ac801e800f003c003800110060f6c66e80ff000e18ac10e806b1f76004c04a8187014a005407e8025020a3e02012c7290e5601fa009c0070c56003c00983710e520442009c00f00024e0a003c03f0142001c1558001012a03fc1ed8013000600e4061836d080e1ca4012807d240a4a1c687844102d2025405290330d4a3dca012c03f0002028400382ab06da101c3888729012a03fc1ed80130006026401c807d240a4a1c6878441006d001e04a803f00a200943958006804b0144009803f0772028404a800101ce017401280b11ad9014601f800101fe0db40bd8406807f06640094037800221c4204813e8027000402b810301c2028499f800102063edc04a818700ae1abc028803f21ae4e0c392872f06da00dc0978013012232240bb4103812a029416d807680af015c11a80a1267e08a47da405781424cfc0008fb706aa00fc04a81870446428438e909d0626007c1db966d07fd014601f80a1267e025400093df02a619d40288355080e336438e87112cda411402b8fb721360cfc0094051812a00fc9ef867502a6028499f818700a2040c39590cb04424242081d06f044242aa028c095030e0004882872b21a500fe050933f0002025401f8fb7030e01441aa822321421ca40814051812a00fc000805101c31cac7f14051812a061c02840c7812a061c05280c3010603f40998081128202fa050c095030e028400080c70c62591c05282d5000203840869247017d04369a29209017d038604a81350149019e00080f880a300047fa4037818600040b48160802347ec0049054801f030c0008097010602040a781b10b22038400f801100ce048c01b8693001e0be477e8d05021a))) (q (ReplayFast.packedGroup 6 0x7c986801301d24bd200dc8e300bd005e002872d0e5e01fc0418017205a41040e181af202a146c72a4017800a1cb4397902d208206e4810400f807e011c006c043001700143968012800b002c00287290161001603f8005001a04a4426800b0106397c7328edf08c2026a006c00b000a01fc02e400b800a016401f8083008e002c00b800d001e006c9768063257e00ec0c08f3900560d041b489648037028c0c180e31c91001e00380da802f002c9558034801b0034007c07f0142002a006c00b00fe0034426800f1f3a070c7d0400f801e3ec41188f90801f070c7bb400d800a3dba005c01b000a01a400e87290e2e00fc023800500fe020c0198017001a003c0168001001601cc01e8031006e55bc95f4037875e00dc02081811eba0f947a84041a1461e541a38bee807b0014394807f001600fc041910925c6034444f8369007900b6041815715be03bc4ff400f80363802006c07f001a020c632810918b1003601f80470106055c0ac800d00da2b7a006c01d000a1ca4019800d0017027c01683e50015003600e803f002e1c5c391801b00b2020c0068acf0fd200ac1c984f90096003c7fc4017803a00fc023807f002e1ca405f815a806f44540c08f5a8067006c700803f008e0164280805900fe309200ec0050249006e01b807f0bf2000401b803f008e001402c808300660074394908d00360344052803d010a18447fc840f0db606cc7fd403d9eae3d4c0d98f548067000401b803d1fd2001402c803f0106049479e8729211a006c0ae80d1014a00ca01ec037000a016401f8083024a014c394908d0036057406880a507ca021479d81b31e71006e3948021003500de00281290e5200b404f805900160f9404b403387ca0212014c03d1c69006601b8fad035e3ea2002c083000a006406240278082011405240079142055c0034005810600040a3804300260004041814701ae4ebc8d79309028200a4080801500ca00cc02c803f00ee024c0138005009a2d2c71384872cd60ccc0304005a4ca001405b40619796045cadc8c2e80670194030807f01061f140198009253258c49d787331d4a015a019c06100fe020c3e2804323f6110c98685db0b9e02bc01992a1093e17146e0813680cb020c984803f1b1e0e3c1ce832d00b2003c691406180fe020c3e287130161016602c80c8807b38ec0dc8e36807300f401c8f6103763d8a01cc03d007206bc7af405f8bce1f142e380af0a0e010c00a849e806b00d496f808300aa01048fb85d30a0e4c6400080f9002a019441d80e0806b00d4094850d00024bf403040358002065c9438035136e065c02f850d0249018601f8174805f022c0d7802e806f06ec0de8fb0804b018401b802503763ac2030d17122ae06f47534025837200da00ec0250271002e000800b0039014e0008fe91fce06cc7f24025804a06cc0e1911c80970cc419983bd267d00a606b91f6804b44440dc910a803703a40734011a61a1b5a005c00b0366071473b400b9cea06ec86c400581a60012001c00b000606ec81340038006004475180b900361ca475a401b8036000c75180b9195e004405d8d43004a1d3c00d80432762013a012c0412c62023c070401b800602ec0088ea30172020c90340118006004474d8ea303723aba008c011035e06ec8ae4011a2da06f48aa400ba03a000e7278003038a409a001cd430036004400580230006118403d80431146142402b400b8036002c008ce151bca180c2df400b8016009489f80b30036452c9558fa7007e011c0c1872f014d002e03d80250036350c025801101ca1da4903916d00a6002c01440119a861f1400880790ace137c8bd404ba3de012c4268011047d012e2a78025003610f4025920301224b2c01492071eca05fc7d9404b9a8645ec90382ad010d009600d8e931d5e180c012842b085e01e400491fb01220272012c603195e350c03d8461004a038402091f709be012c05696670e35006e0338e9300460184286806b2596006c014406b80c214146578d4301c10186657863b1a86018442691ef047d019e8088075035e45940d78d4300523814033850501c1019e6a180291c0a018602b84df01c1015e01280e1008247dc2e985cf05f6134a014c047011200a2028c06300a100f606e8e2a807306f40dc8e2a806f457c0d78e9c8063259c03e8a42804701ec01180010062031c0a340238002051402b80cb006e008c07c80550142027404a80430e221cac28b803d011900de07e803901d2033c02b803712a205140008099084e0a2c59c403981fe015c0a280390002020407b8099006a3c5496e872b1e36088c790403980c2019c01c816d00c603fc9a7406180c2083c01c80010ec500e60308039000201bc90280570e5601ac7db8223219d01ae01c9023017a02a4066806b033e050c81840a9807201bc902806120ea015c3958223221d01be05e86292635019e05e806680c3408c03781c3205e018405e80670c5202647eb803901fe000496e8647190e00d46a5849501d501be03080bd000242c407c806f0002437407f80a9228a442437040a981fe000496e9201006a4bba030c039000205b401180f501fe02a485892ff0c56018490092dd0c8e321c06a80351a9612544a88427015502a6054802301fe000407a816d007206cc85a92ff0c56018490092dd0c8e321c06a80351a96) (q (ReplayFast.packedGroup 3 0x436c4007810612240054003800a1cbc03f80830006001c00493af001a003e045802f01c50036060805104b1002603f80050e5a002422180b104b1001e001800f000a1cb43978083001a04a49d78489004e013c02d80050e5e04a4022803901061cb4012807f007e1e44009800706da056c44f4013803200a2006c003000a1cbc04188250249000e00980050e5e000c041800d11d60492009c003000a1cbc0948083001a4c6402a4003802e003c002872d0e5e01fc01f8083002a004c00187c50036015c6c780488007000c010808b01e21ab462e800125fa030c0388c7918de2a045788d2b0169004e000851b00c6) (ReplayFast.packedGroup 1 0x23000601fc00380050e5e1cb4004800f0002018c0084009800a1cbc092800780060014396872f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36255 : (runProg 6 (evenMask 217) (s36255,get4 s36255 0) p36255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R (R Z7439 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z926,(R Z5072 u127 127),Z926,Z926⟩,⟨Z1654,(R (R Z5701 u91 91) u127 127),Z1654,Z1654⟩,⟨(R u113 Z2550 113),(R Z6608 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7534,(R u65 Z221 65)⟩,⟨Z1138,(R (R Z5188 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1947,(R Z5865 u127 127),Z1947,Z1947⟩,⟨Z2805,Z6829,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z421 1),Z4442,Z7677,(R u1 Z421 1)⟩,⟨(R u93 Z1286 93),Z5427,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),(R Z6208 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,(R (R Z7076 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z568,Z4955,(R Z7826 u44 44),Z568⟩,⟨(R u29 Z1475 29),(R Z5571 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),Z6409,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,(R (R Z7306 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R (R Z7460 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z990 20),Z5110,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1734,(R Z5737 u127 127),Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z6737,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4113 u62 62) u126 126),Z7577,(R u72 Z277 72)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z5992,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,(R Z6857 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z478,(R (R Z4547 u62 62) u126 126),(R Z7706 u104 104),Z478⟩,⟨Z1341,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1341,Z1341⟩,⟨(R u124 Z2271 124),(R (R Z6305 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3091 124),(R Z7121 u44 44),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z611,(R Z4981 u100 100),Z611,Z611⟩,⟨(R u93 Z1496 93),Z5602,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u44 44),Z6446,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3455,Z7347,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R (R Z7478 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z1006 20),(R Z5131 u91 91),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1811,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1811,Z1811⟩,⟨(R Z2649 u60 60),(R (R Z6781 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z317,Z4198,(R Z7613 u44 44),Z317⟩,⟨Z1196,Z5259,Z1196,Z1196⟩,⟨Z2083,Z6049,Z2083,Z2083⟩,⟨Z2871,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z506,(R (R Z4686 u62 62) u126 126),(R Z7746 u104 104),Z506⟩,⟨Z1370,(R Z5493 u127 127),Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5010 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z6486,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3531,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7503,(R u65 Z117 65)⟩,⟨Z1107,(R (R Z5156 u100 100) u127 127),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5816 u62 62) u126 126) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6801,Z2763,Z2763⟩⟩,⟨⟨Z343,Z4334,(R Z7652 u104 104),Z343⟩,⟨Z1229,(R Z5297 u127 127),Z1229,Z1229⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R u113 Z2921 113),(R Z6974 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z538,(R Z4909 u91 91),Z7790,Z538⟩,⟨(R u20 Z1421 20),Z5533,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7259,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5050 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5666 u91 91) u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,(R (R Z7422 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7444 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R Z5092 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1658 u80 80),(R Z5708 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6620 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3881,Z7552,Z244⟩,⟨Z1143,(R Z5210 u91 91),Z1143,Z1143⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨Z2820,Z6833,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R Z4470 u91 91),Z7687,(R u65 Z446 65)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨Z2220,Z6246,Z2220,Z2220⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7081 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4962,Z7845,(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z5577,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z6418 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z994 20),(R Z5115 u91 91),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1756,Z5743,Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6755,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4123,Z7582,(R u72 Z285 72)⟩,⟨Z1172,(R Z5235 u91 91),Z1172,Z1172⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6004 u44 44),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2852,(R Z6863 u44 44),Z2852,Z2852⟩⟩,⟨⟨Z489,(R Z4576 u100 100),(R Z7713 u44 44),Z489⟩,⟨Z1348,Z5458,Z1348,Z1348⟩,⟨(R u124 Z2278 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3095 124),(R (R Z7145 u44 44) u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z615,(R Z4991 u91 91),Z615,Z615⟩,⟨Z1500,(R Z5608 u100 100),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u44 44),Z6456,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3462,(R Z7362 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R (R Z7484 u16 16) u80 80),Z87⟩,⟨(R u20 Z1010 20),(R (R Z5137 u91 91) u127 127),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1822,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4215 u100 100),Z7624,(R u72 Z328 72)⟩,⟨Z1200,(R (R Z5266 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6056,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2879,(R (R Z6945 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z510,(R (R Z4703 u62 62) u126 126),(R Z7753 u44 44),Z510⟩,⟨Z1381,(R (R Z5501 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u45 Z2312 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,Z7203,Z3234,Z3234⟩⟩,⟨⟨(R Z719 u80 80),(R Z5017 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2500 49),(R Z6504 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3538,(R (R Z7408 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7513,(R u65 Z127 65)⟩,⟨Z1116,(R (R Z5163 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5843,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,(R Z6810 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4363 u62 62) u126 126),(R (R Z7660 u44 44) u104 104),(R u72 Z380 72)⟩,⟨Z1236,(R Z5302 u127 127),Z1236,Z1236⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨Z2946,Z6991,Z2946,Z2946⟩⟩,⟨⟨Z545,(R (R Z4919 u62 62) u126 126),(R (R Z7800 u44 44) u104 104),Z545⟩,⟨(R u20 Z1430 20),Z5538,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨Z3320,(R (R Z7294 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5058,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1628,(R Z5674 u91 91),Z1628,Z1628⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R (R Z7448 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u20 Z941 20),Z5098,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5718,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6632 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z264,Z3885,Z7560,Z264⟩,⟨Z1147,Z5217,Z1147,Z1147⟩,⟨(R Z1971 u104 104),Z5974,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2835 u127 127),(R Z6841 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z460,(R (R (R Z4508 u62 62) u91 91) u126 126),Z7691,Z460⟩,⟨Z1321,Z5439,Z1321,Z1321⟩,⟨Z2235,(R (R Z6294 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z3083 124),Z7085,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z593,Z4968,Z593,Z593⟩,⟨(R u93 Z1488 93),(R (R (R Z5586 u62 62) u126 126) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6428,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,(R Z7324 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z998 20),Z5120,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1762 u100 100),(R Z5749 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4147,(R Z7590 u44 44),(R u72 Z289 72)⟩,⟨Z1179,(R Z5246 u127 127),Z1179,Z1179⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨Z2856,Z6873,Z2856,Z2856⟩⟩,⟨⟨Z497,Z4608,Z7723,Z497⟩,⟨Z1356,(R Z5463 u127 127),Z1356,Z1356⟩,⟨(R u124 Z2287 124),(R (R Z6316 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3099 124),Z7182,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4998 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6466 u44 44),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3467,(R Z7371 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z7489,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z5142,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5796,Z1830,Z1830⟩,⟨Z2731,(R (R Z6790 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4248 u62 62) u126 126),Z7637,(R u72 Z332 72)⟩,⟨Z1205,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1205,Z1205⟩,⟨(R u109 Z2128 109),(R Z6070 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2888,Z6950,Z2888,Z2888⟩⟩,⟨⟨Z516,(R (R Z4716 u62 62) u126 126),(R (R Z7769 u44 44) u104 104),Z516⟩,⟨Z1385,(R (R Z5519 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u109 Z2316 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3272,Z7228,Z3272,Z3272⟩⟩,⟨⟨Z724,(R (R Z5027 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z5653 u91 91) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6516,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,(R (R Z7412 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z7521,Z139⟩,⟨Z1125,Z5174,Z1125,Z1125⟩,⟨Z1928,(R Z5849 u127 127),Z1928,Z1928⟩,⟨(R Z2782 u126 126),Z6817,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4386,(R Z7666 u104 104),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1243 72),(R (R Z5308 u62 62) u126 126),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2186,Z6178,Z2186,Z2186⟩,⟨(R u124 Z2975 124),(R Z7010 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4927 u100 100),(R Z7807 u104 104),(R Z559 u91 91)⟩,⟨(R u124 Z1458 124),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2334 45),Z6384,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3326,(R (R Z7298 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5062,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1632 u16 16),(R Z5689 u91 91),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2524 49),(R Z6576 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,(R (R Z7430 u16 16) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z5104,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5724 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4077,Z7572,(R Z269 u8 8)⟩,⟨Z1155,(R Z5223 u91 91),Z1155,Z1155⟩,⟨Z1975,Z5984,Z1975,Z1975⟩,⟨Z2843,(R Z6849 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z472,Z4534,(R Z7697 u104 104),Z472⟩,⟨Z1328,(R Z5445 u91 91),Z1328,Z1328⟩,⟨Z2239,(R (R Z6300 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u124 Z3087 124),(R Z7099 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z601,(R (R Z4977 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1492 93),(R Z5594 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6436,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3437,Z7341,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R (R (R Z7473 u16 16) u44 44) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z1002 20),(R Z5126 u127 127),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1788 u39 39),(R Z5757 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R Z6772 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z293,(R (R Z4183 u62 62) u126 126),(R Z7606 u104 104),Z293⟩,⟨Z1184,(R Z5253 u91 91),Z1184,Z1184⟩,⟨(R Z2051 u39 39),Z6034,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2865,(R (R Z6932 u16 16) u80 80),Z2865,Z2865⟩⟩,⟨⟨Z501,(R (R Z4666 u62 62) u126 126),Z7740,Z501⟩,⟨Z1363,(R (R Z5479 u62 62) u126 126),Z1363,Z1363⟩,⟨(R u45 Z2299 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3103 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5003,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6474,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3506,(R (R Z7400 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,Z7495,(R u1 Z103 1)⟩,⟨Z1091,(R Z5150 u100 100),Z1091,Z1091⟩,⟨(R Z1839 u44 44),(R (R Z5805 u62 62) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2756 u62 62),Z6794,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4322 u91 91),Z7643,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u20 Z1212 20),Z5281,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2157 u44 44),Z6080,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2892 u104 104),Z6959,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z522,(R (R (R Z4731 u62 62) u126 126) u127 127),(R Z7776 u44 44),Z522⟩,⟨(R u20 Z1415 20),(R Z5527 u91 91),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2320 109),Z6354,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3307 124),(R Z7241 u44 44),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z750,(R (R Z5045 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1569 29),(R Z5658 u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R Z6540 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,(R (R Z7417 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3852,Z7527,(R u72 Z172 72)⟩,⟨Z1133,(R (R Z5181 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1940,(R (R Z5858 u62 62) u126 126),Z1940,Z1940⟩,⟨(R Z2786 u126 126),(R Z6821 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R Z4415 u62 62) u126 126),(R Z7671 u44 44),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u29 Z1255 29),Z5422,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R Z6202 u104 104),Z2209,Z2209⟩,⟨(R u124 Z2988 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4935 u62 62) u126 126),(R Z7816 u104 104),(R Z563 u91 91)⟩,⟨(R u29 Z1471 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z6402,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3337,(R (R Z7302 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z898 20),Z5067,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1645,(R (R (R Z5696 u62 62) u91 91) u126 126),Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R (R Z7435 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R (R Z7440 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z927,Z5089,Z927,Z927⟩,⟨(R Z1655 u80 80),(R (R (R Z5703 u62 62) u91 91) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6610 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7546 u44 44),(R u65 Z226 65)⟩,⟨Z1139,(R (R (R Z5192 u62 62) u126 126) u127 127),Z1139,Z1139⟩,⟨Z1948,(R (R (R Z5868 u62 62) u126 126) u127 127),Z1948,Z1948⟩,⟨(R u103 Z2816 103),Z6830,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4454,Z7678,(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z6210,Z2215,Z2215⟩,⟨(R Z3023 u60 60),(R (R Z7077 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z573,(R Z4956 u100 100),Z7833,Z573⟩,⟨(R u29 Z1476 29),Z5572,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2381 u126 126),Z6410,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3372,Z7308,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z991 20),Z5111,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,Z5739,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6742,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,(R (R Z4114 u62 62) u126 126),Z7578,Z281⟩,⟨Z1169,Z5231,Z1169,Z1169⟩,⟨(R u103 Z2022 103),Z5996,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2848,(R Z6858 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z483,(R (R Z4548 u62 62) u126 126),(R Z7707 u104 104),Z483⟩,⟨Z1342,(R (R Z5453 u91 91) u127 127),Z1342,Z1342⟩,⟨Z2272,(R (R Z6306 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u124 Z3092 124),Z7122,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4986,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5603,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6450,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3456,(R Z7354 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7479 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z1007 20),(R Z5132 u91 91),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1815 u100 100),(R Z5775 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2659 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4206 u91 91),(R Z7617 u44 44),(R (R Z322 u8 8) u39 39)⟩,⟨Z1197,Z5262,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2873,(R (R Z6940 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z507,(R (R Z4687 u62 62) u126 126),(R Z7747 u104 104),Z507⟩,⟨Z1375,(R (R Z5497 u62 62) u126 126),Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3216,(R (R Z7197 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z695 u16 16),(R Z5011 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1552 u126 126),Z5639,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2495 49),Z6490,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3533,(R (R Z7405 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R Z7505 u44 44),(R u65 Z118 65)⟩,⟨Z1108,Z5158,Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6805,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z344 103),Z4336,(R Z7653 u44 44),(R u103 Z344 103)⟩,⟨(R u72 Z1230 72),Z5298,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2176,Z6132,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z6975 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,Z4910,(R (R Z7797 u44 44) u104 104),Z539⟩,⟨(R u20 Z1424 20),Z5535,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2325 109),(R Z6374 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R Z7266 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z776,(R (R Z5052 u62 62) u126 126),Z776,Z776⟩,⟨Z1606,(R (R (R (R Z5670 u62 62) u91 91) u100 100) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6550,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,(R (R Z7423 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R Z933 u84 84),Z5093,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5713 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6624 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3882,Z7553,Z247⟩,⟨Z1144,Z5211,Z1144,Z1144⟩,⟨Z1968,Z5960,Z1968,Z1968⟩,⟨(R u103 Z2823 103),Z6834,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4498 u91 91),Z7688,(R u65 Z447 65)⟩,⟨Z1309,Z5434,Z1309,Z1309⟩,⟨Z2223,Z6256,Z2223,Z2223⟩,⟨(R u124 Z3079 124),Z7082,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4964 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z6420 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,Z7316,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z995 20),Z5116,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1759 u100 100),(R (R Z5745 u62 62) u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2605 113),(R Z6756 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4124,Z7583,(R u72 Z286 72)⟩,⟨Z1173,Z5238,Z1173,Z1173⟩,⟨(R (R u103 Z2027 103) u104 104),Z6006,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2853,(R Z6864 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z491,(R (R (R Z4582 u62 62) u100 100) u126 126),(R Z7717 u44 44),Z491⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u124 Z2280 124),(R (R Z6311 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3096 124),(R Z7151 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4992 u91 91) u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5610 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6458,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3463,(R Z7363 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R (R Z7485 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z1011 20),(R Z5138 u100 100),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1824,(R (R (R Z5784 u62 62) u100 100) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4231,Z7626,(R u72 Z329 72)⟩,⟨Z1201,(R Z5267 u127 127),Z1201,Z1201⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2881,Z6947,Z2881,Z2881⟩⟩,⟨⟨Z511,(R (R Z4704 u62 62) u126 126),Z7754,Z511⟩,⟨Z1382,(R (R Z5504 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2313 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3235,(R Z7220 u44 44),Z3235,Z3235⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5019 u62 62) u100 100) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),(R Z6508 u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3540,(R (R Z7409 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R Z7515 u44 44),(R u65 Z128 65)⟩,⟨Z1117,(R Z5164 u127 127),Z1117,Z1117⟩,⟨Z1924,(R (R Z5845 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2776,(R Z6811 u44 44),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4364 u62 62) u126 126),(R Z7661 u104 104),(R u72 Z382 72)⟩,⟨(R u72 Z1237 72),Z5303,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6994 u44 44),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z547,(R Z4920 u127 127),(R (R Z7802 u44 44) u104 104),Z547⟩,⟨Z1451,(R (R Z5540 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2330 45),Z6380,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,(R (R Z7295 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5059,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1629 u16 16),(R Z5676 u91 91),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R (R Z7427 u16 16) u44 44) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z7451 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z962,(R (R Z5100 u62 62) u126 126),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5719,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z6642 u44 44),Z2574,Z2574⟩⟩,⟨⟨Z265,Z3886,Z7567,Z265⟩,⟨Z1148,Z5218,Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z5978,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6843,Z2840,Z2840⟩⟩,⟨⟨Z465,(R Z4514 u100 100),Z7692,Z465⟩,⟨Z1322,(R (R Z5441 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2236,(R (R Z6296 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z3084 124),Z7086,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z595,Z4970,Z595,Z595⟩,⟨(R u93 Z1489 93),(R Z5587 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6430,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3432,(R Z7325 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z999 20),Z5121,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1763,(R (R (R Z5752 u62 62) u126 126) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6766,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4154,Z7592,Z290⟩,⟨Z1180,(R Z5247 u91 91),Z1180,Z1180⟩,⟨Z2042,Z6020,Z2042,Z2042⟩,⟨Z2857,Z6874,Z2857,Z2857⟩⟩,⟨⟨Z498,(R (R Z4614 u62 62) u126 126),Z7726,Z498⟩,⟨Z1357,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1357,Z1357⟩,⟨(R Z2290 u100 100),(R (R (R Z6317 u16 16) u80 80) u104 104),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3100 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5616 u100 100) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2484 u80 80),(R Z6468 u44 44),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,Z7383,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,Z7490,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z5144,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5798,Z1831,Z1831⟩,⟨Z2734,(R (R Z6791 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4314,Z7638,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u20 Z1206 20),(R (R Z5276 u100 100) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2133,(R Z6072 u104 104),Z2133,Z2133⟩,⟨(R Z2889 u104 104),(R Z6952 u44 44),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z517,(R Z4717 u127 127),(R Z7770 u104 104),Z517⟩,⟨Z1386,(R Z5521 u91 91),Z1386,Z1386⟩,⟨(R u109 Z2317 109),Z6349,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3273,Z7238,Z3273,Z3273⟩⟩,⟨⟨(R Z745 u16 16),Z5038,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5654 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6526,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,(R (R Z7413 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3845,Z7522,Z141⟩,⟨Z1127,(R (R Z5176 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1934,(R (R (R Z5852 u62 62) u126 126) u127 127),Z1934,Z1934⟩,⟨Z2783,Z6818,Z2783,Z2783⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4406,(R Z7667 u44 44),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u72 Z1247 72),(R Z5309 u127 127),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨(R u124 Z2976 124),(R Z7011 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z560,Z4931,(R Z7808 u104 104),Z560⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5550 u100 100) u127 127),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2336 45),Z6385,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5063 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1637,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1637,Z1637⟩,⟨(R u49 Z2525 49),Z6578,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R (R Z7432 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R (R Z7455 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z5106,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6672,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4078,Z7573,(R Z270 u8 8)⟩,⟨Z1158,Z5224,Z1158,Z1158⟩,⟨(R Z1976 u104 104),Z5986,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2844,Z6851,Z2844,Z2844⟩⟩,⟨⟨Z475,Z4538,(R Z7698 u44 44),Z475⟩,⟨Z1330,(R Z5447 u91 91),Z1330,Z1330⟩,⟨Z2240,(R (R Z6302 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3088 124),(R Z7100 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z605,(R Z4978 u127 127),Z605,Z605⟩,⟨(R u93 Z1493 93),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6440,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,Z7342,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R Z7474 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),(R Z5127 u91 91),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1789,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1789,Z1789⟩,⟨Z2628,Z6773,Z2628,Z2628⟩⟩,⟨⟨Z298,(R (R Z4184 u62 62) u126 126),(R Z7607 u104 104),Z298⟩,⟨Z1187,(R Z5254 u91 91),Z1187,Z1187⟩,⟨(R (R Z2052 u8 8) u39 39),Z6036,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2867,(R (R Z6933 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z502,(R (R Z4667 u62 62) u126 126),(R (R Z7741 u44 44) u104 104),Z502⟩,⟨Z1364,(R Z5480 u127 127),Z1364,Z1364⟩,⟨(R u45 Z2302 45),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3104 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5005,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5624 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),Z6476,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3512,(R (R Z7401 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,Z7496,(R u1 Z104 1)⟩,⟨Z1095,(R Z5151 u100 100),Z1095,Z1095⟩,⟨(R Z1840 u44 44),(R (R Z5809 u62 62) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2757,Z6795,Z2757,Z2757⟩⟩,⟨⟨Z340,Z4325,(R Z7644 u104 104),Z340⟩,⟨(R u20 Z1214 20),(R (R Z5283 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2158 u44 44),Z6082,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2895 49),Z6966,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,(R (R (R Z4732 u62 62) u126 126) u127 127),(R Z7777 u44 44),Z524⟩,⟨Z1416,(R (R (R Z5530 u62 62) u91 91) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2321 109),Z6356,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3308 124),Z7255,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z5046 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5659 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z6542 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,(R (R Z7418 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3854,Z7529,(R u72 Z178 72)⟩,⟨Z1134,(R Z5182 u127 127),Z1134,Z1134⟩,⟨Z1943,(R Z5859 u127 127),Z1943,Z1943⟩,⟨Z2787,(R Z6822 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R (R Z4416 u62 62) u126 126),(R Z7672 u44 44),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u29 Z1260 29),Z5424,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2210 u44 44),(R Z6204 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,(R (R Z7069 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z564 u91 91),(R Z4936 u127 127),(R Z7818 u44 44),(R Z564 u91 91)⟩,⟨(R u29 Z1472 29),(R Z5558 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z6404,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,(R (R Z7303 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z900,Z5068,Z900,Z900⟩,⟨Z1647,(R (R Z5697 u91 91) u127 127),Z1647,Z1647⟩,⟨(R u49 Z2530 49),Z6596,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R Z7442 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),(R Z5090 u91 91),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1656 u80 80),(R (R Z5704 u91 91) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),(R Z6612 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R Z7547 u44 44),(R u65 Z227 65)⟩,⟨Z1140,Z5208,Z1140,Z1140⟩,⟨Z1950,(R (R (R Z5871 u62 62) u126 126) u127 127),Z1950,Z1950⟩,⟨Z2817,(R Z6831 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4462 u62 62) u126 126),Z7681,(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R Z5430 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,Z6212,Z2217,Z2217⟩,⟨(R u124 Z3028 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z579,Z4957,Z7836,Z579⟩,⟨(R u29 Z1477 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3373,Z7310,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z992 20),(R (R Z5113 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,(R (R Z5741 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,(R (R Z4115 u62 62) u126 126),(R Z7580 u104 104),Z282⟩,⟨Z1170,(R (R Z5233 u62 62) u126 126),Z1170,Z1170⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,(R Z6860 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z486,(R Z4556 u100 100),(R Z7708 u104 104),Z486⟩,⟨Z1344,Z5455,Z1344,Z1344⟩,⟨(R u124 Z2274 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3093 124),(R Z7130 u44 44),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4989 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1498 93),Z5604,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6452,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3458,(R Z7355 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7481 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z1008 20),(R Z5133 u91 91),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1819,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1819,Z1819⟩,⟨(R u124 Z2665 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4207 u91 91),Z7618,(R (R Z323 u8 8) u39 39)⟩,⟨Z1198,Z5263,Z1198,Z1198⟩,⟨Z2107,Z6052,Z2107,Z2107⟩,⟨Z2875,(R (R Z6941 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z508,(R (R Z4701 u62 62) u126 126),(R Z7748 u44 44),Z508⟩,⟨Z1376,(R Z5498 u127 127),Z1376,Z1376⟩,⟨(R u45 Z2308 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3232,(R (R Z7200 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨Z696,(R Z5014 u100 100),Z696,Z696⟩,⟨Z1553,(R (R Z5641 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6492,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3534,(R (R Z7406 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,Z7506,(R u65 Z125 65)⟩,⟨Z1111,Z5159,Z1111,Z1111⟩,⟨(R u109 Z1906 109),(R (R Z5841 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6806,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z345 103),Z4354,Z7654,(R u103 Z345 103)⟩,⟨Z1231,Z5299,Z1231,Z1231⟩,⟨Z2177,(R Z6142 u44 44),Z2177,Z2177⟩,⟨(R u113 Z2939 113),(R Z6984 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z542,(R Z4911 u100 100),(R (R Z7798 u44 44) u104 104),Z542⟩,⟨Z1425,Z5536,Z1425,Z1425⟩,⟨(R u109 Z2326 109),(R Z6375 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5053 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1624,(R (R (R Z5671 u91 91) u100 100) u127 127),Z1624,Z1624⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R (R Z7424 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z21 65)⟩,⟨Z934,Z5096,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6628 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z3883,Z7555,Z255⟩,⟨Z1145,(R Z5212 u100 100),Z1145,Z1145⟩,⟨Z1969,(R (R Z5970 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u103 Z2829 103),Z6838,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,(R (R (R Z4506 u62 62) u91 91) u126 126),(R Z7689 u104 104),Z455⟩,⟨Z1310,Z5436,Z1310,Z1310⟩,⟨Z2224,(R Z6266 u44 44),Z2224,Z2224⟩,⟨(R u124 Z3080 124),Z7083,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4965 u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5580 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),(R Z6424 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3415,Z7320,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z996 20),(R Z5117 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1760 u100 100),(R Z5746 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2612 113),(R Z6757 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4134,Z7587,(R u72 Z287 72)⟩,⟨Z1175,Z5243,Z1175,Z1175⟩,⟨(R (R u103 Z2028 103) u104 104),Z6008,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2854,(R Z6868 u44 44),Z2854,Z2854⟩⟩,⟨⟨Z492,(R (R (R Z4583 u62 62) u100 100) u126 126),Z7718,Z492⟩,⟨Z1354,Z5460,Z1354,Z1354⟩,⟨Z2281,(R (R Z6312 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u124 Z3097 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4996 u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5611 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,Z6460,Z2467,Z2467⟩,⟨Z3464,Z7364,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R (R Z7486 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1042,Z5139,Z1042,Z1042⟩,⟨Z1825,(R (R Z5785 u100 100) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4246 u62 62) u126 126),(R Z7635 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u20 Z1202 20),(R Z5268 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2121 109),Z6064,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2884,Z6948,Z2884,Z2884⟩⟩,⟨⟨Z512,(R (R Z4714 u62 62) u126 126),Z7758,Z512⟩,⟨Z1383,(R Z5505 u127 127),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z7222,Z3237,Z3237⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5020 u100 100) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5649 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3559,(R (R Z7410 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,Z7516,(R u65 Z129 65)⟩,⟨Z1119,Z5172,Z1119,Z1119⟩,⟨Z1925,(R Z5846 u127 127),Z1925,Z1925⟩,⟨Z2779,Z6812,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z385 72),(R Z4366 u127 127),(R Z7662 u104 104),(R u72 Z385 72)⟩,⟨(R u72 Z1241 72),(R (R Z5305 u62 62) u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2184,(R (R Z6174 u16 16) u80 80),Z2184,Z2184⟩,⟨(R Z2970 u60 60),Z7004,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z551,(R Z4925 u91 91),(R Z7803 u104 104),Z551⟩,⟨(R u124 Z1452 124),(R Z5541 u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,(R (R Z7296 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5060,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1630 u16 16),(R (R (R Z5678 u62 62) u91 91) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2522,(R Z6572 u104 104),Z2522,Z2522⟩,⟨Z3615,(R (R Z7428 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R (R Z7452 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z981,(R Z5101 u127 127),Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5721,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨Z266,Z4051,(R Z7570 u104 104),Z266⟩,⟨Z1149,(R (R Z5220 u62 62) u126 126),Z1149,Z1149⟩,⟨(R Z1973 u104 104),Z5980,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6847,Z2841,Z2841⟩⟩,⟨⟨Z466,Z4518,Z7695,Z466⟩,⟨Z1323,(R Z5442 u127 127),Z1323,Z1323⟩,⟨Z2237,(R (R Z6298 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u124 Z3085 124),(R Z7088 u44 44),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z599,Z4972,Z599,Z599⟩,⟨(R u93 Z1490 93),(R Z5589 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6432,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3433,Z7332,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z1000 20),Z5123,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1765,(R Z5754 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4167,(R Z7598 u44 44),Z291⟩,⟨Z1181,(R (R Z5248 u91 91) u100 100),Z1181,Z1181⟩,⟨Z2044,Z6024,Z2044,Z2044⟩,⟨Z2859,Z6877,Z2859,Z2859⟩⟩,⟨⟨Z499,(R (R Z4615 u62 62) u126 126),(R Z7733 u104 104),Z499⟩,⟨Z1358,Z5474,Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3101 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5001 u91 91) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5618,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6470,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3496,(R (R Z7398 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7491,(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z5800 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2750,(R (R Z6792 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z334 72),Z4316,Z7641,(R u72 Z334 72)⟩,⟨(R u20 Z1208 20),Z5279,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2136,(R Z6074 u44 44),Z2136,Z2136⟩,⟨(R Z2890 u104 104),Z6953,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z518,(R (R (R Z4729 u62 62) u126 126) u127 127),(R Z7771 u104 104),Z518⟩,⟨Z1413,(R Z5523 u91 91),Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3274,Z7239,Z3274,Z3274⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5040 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5656 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3847,(R Z7524 u44 44),(R u20 Z161 20)⟩,⟨Z1128,(R Z5177 u127 127),Z1128,Z1128⟩,⟨Z1936,Z5853,Z1936,Z1936⟩,⟨(R Z2784 u126 126),Z6819,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z4413 u62 62) u126 126),(R Z7668 u44 44),(R (R u72 Z402 72) u104 104)⟩,⟨(R Z1249 u84 84),(R (R (R Z5312 u62 62) u126 126) u127 127),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,⟨(R u124 Z2986 124),(R Z7016 u44 44),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4932,(R Z7811 u104 104),(R Z561 u91 91)⟩,⟨(R u29 Z1468 29),Z5552,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6393,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z883,Z5064,Z883,Z883⟩,⟨Z1641,(R (R Z5692 u91 91) u127 127),Z1641,Z1641⟩,⟨(R u49 Z2527 49),Z6580,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,(R (R Z7433 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R (R Z7456 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z5108,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1723,Z5734,Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R Z6724 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4083 u100 100),Z7575,(R u72 Z275 72)⟩,⟨Z1160,(R Z5225 u100 100),Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z5988,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2845,Z6855,Z2845,Z2845⟩⟩,⟨⟨Z476,(R (R Z4545 u62 62) u126 126),Z7699,Z476⟩,⟨Z1335,(R Z5449 u91 91),Z1335,Z1335⟩,⟨Z2241,(R (R Z6303 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u124 Z3089 124),Z7106,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z606,(R Z4979 u91 91),Z606,Z606⟩,⟨(R u93 Z1494 93),(R (R Z5597 u91 91) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6442,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3452,(R Z7345 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),(R (R Z5128 u91 91) u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1808 103),(R (R Z5760 u100 100) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u20 Z2644 20),(R (R Z6779 u16 16) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z300,(R Z4188 u127 127),(R Z7611 u104 104),Z300⟩,⟨Z1193,(R (R (R Z5256 u62 62) u91 91) u126 126),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6042 u16 16) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2868,(R (R Z6934 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z503,(R (R Z4668 u62 62) u126 126),(R Z7742 u104 104),Z503⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z671,Z5006,Z671,Z671⟩,⟨(R u93 Z1531 93),Z5632,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6478,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3527,(R (R Z7402 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z7500,(R u65 Z115 65)⟩,⟨Z1096,(R Z5153 u100 100),Z1096,Z1096⟩,⟨(R Z1844 u44 44),(R (R Z5812 u62 62) u126 126),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2758 u62 62),(R Z6799 u44 44),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4326,(R Z7645 u44 44),(R u103 Z341 103)⟩,⟨Z1216,(R Z5284 u127 127),Z1216,Z1216⟩,⟨(R Z2159 u44 44),Z6084,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2907 49),Z6971,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z531,Z4904,Z7782,Z531⟩,⟨(R u20 Z1418 20),(R (R Z5531 u91 91) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),Z6357,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3309 124),Z7256,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z772 u80 80),Z5047,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5661 u62 62) u91 91) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z6544 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R (R Z7419 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3855,(R Z7532 u44 44),(R (R Z191 u84 84) u100 100)⟩,⟨Z1136,Z5183,Z1136,Z1136⟩,⟨Z1945,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1945,Z1945⟩,⟨Z2796,Z6823,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),(R Z4422 u91 91),Z7673,(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),Z5425,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2211 u44 44),(R Z6206 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2997 u126 126),(R (R Z7070 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z565,Z4952,(R Z7819 u44 44),Z565⟩,⟨(R u29 Z1473 29),Z5566,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,(R (R Z7304 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z901,Z5069,Z901,Z901⟩,⟨Z1650,(R Z5698 u91 91),Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z6600,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7443 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),Z5091,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5707 u62 62) u91 91) u126 126) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6616 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7551 u44 44),(R u65 Z232 65)⟩,⟨Z1142,Z5209,Z1142,Z1142⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u103 Z2819 103),(R Z6832 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4463 u62 62) u126 126),Z7684,(R u65 Z441 65)⟩,⟨(R Z1304 u91 91),(R Z5431 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2219,(R (R Z6234 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3033 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4959,Z7839,(R Z586 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5576 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3382,(R Z7313 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R (R (R Z7463 u16 16) u80 80) u104 104),Z35⟩,⟨(R u20 Z993 20),(R Z5114 u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1755,(R Z5742 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6750,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4116 u62 62) u126 126),(R Z7581 u44 44),(R u72 Z284 72)⟩,⟨Z1171,(R Z5234 u127 127),Z1171,Z1171⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6002 u44 44),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2851,(R Z6862 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z488,(R Z4567 u100 100),(R Z7711 u104 104),Z488⟩,⟨Z1347,Z5457,Z1347,Z1347⟩,⟨Z2275,(R (R Z6309 u16 16) u80 80),Z2275,Z2275⟩,⟨(R u124 Z3094 124),(R Z7138 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4990 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2459 u16 16),Z6454,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3460,Z7357,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7482 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),(R (R (R Z5136 u62 62) u91 91) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,(R (R Z5778 u100 100) u127 127),Z1821,Z1821⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6784 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4213 u100 100),Z7622,(R (R Z325 u8 8) u39 39)⟩,⟨Z1199,Z5264,Z1199,Z1199⟩,⟨(R u109 Z2110 109),Z6054,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R (R Z6944 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z509,(R (R Z4702 u62 62) u126 126),(R Z7749 u44 44),Z509⟩,⟨Z1380,Z5499,Z1380,Z1380⟩,⟨(R u45 Z2309 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3233,Z7202,Z3233,Z3233⟩⟩,⟨⟨(R Z718 u80 80),(R Z5015 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5642 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z6496,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3536,(R (R Z7407 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7511,(R u65 Z126 65)⟩,⟨Z1114,Z5161,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5842 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,Z6807,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4362 u62 62) u126 126),Z7655,(R u103 Z346 103)⟩,⟨(R u72 Z1235 72),(R (R Z5301 u62 62) u126 126),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2180,Z6146,Z2180,Z2180⟩,⟨Z2942,Z6987,Z2942,Z2942⟩⟩,⟨⟨Z543,Z4915,(R (R Z7799 u44 44) u104 104),Z543⟩,⟨(R u20 Z1427 20),Z5537,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2328 109),(R Z6376 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R (R Z7293 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5673 u91 91),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R (R Z7425 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R (R Z7447 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z936,Z5097,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5716 u100 100) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6630 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z3884,Z7556,Z256⟩,⟨Z1146,Z5213,Z1146,Z1146⟩,⟨Z1970,(R (R Z5972 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u103 Z2832 103),(R Z6840 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,(R (R (R Z4507 u62 62) u91 91) u126 126),(R Z7690 u44 44),Z459⟩,⟨Z1315,Z5437,Z1315,Z1315⟩,⟨Z2229,Z6270,Z2229,Z2229⟩,⟨(R u124 Z3081 124),Z7084,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4967 u91 91),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6426,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z7321,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z997 20),Z5118,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1761 u100 100),(R (R Z5748 u62 62) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4146,(R Z7589 u104 104),(R u72 Z288 72)⟩,⟨Z1178,(R (R Z5245 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u103 Z2029 103),Z6012,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2855,Z6869,Z2855,Z2855⟩⟩,⟨⟨Z496,(R (R (R Z4584 u62 62) u100 100) u126 126),Z7719,Z496⟩,⟨Z1355,(R (R Z5462 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u124 Z2284 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3098 124),(R Z7181 u44 44),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4997 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5613 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),(R Z6464 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3465,(R (R Z7370 u44 44) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R (R Z7488 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5141,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R (R (R (R Z5788 u62 62) u100 100) u126 126) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4247 u62 62) u126 126),(R Z7636 u44 44),(R u72 Z331 72)⟩,⟨Z1203,(R Z5271 u100 100),Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z6068,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u104 104),Z6949,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z513,(R (R Z4715 u62 62) u126 126),Z7762,Z513⟩,⟨Z1384,(R (R (R Z5508 u62 62) u126 126) u127 127),Z1384,Z1384⟩,⟨(R u109 Z2315 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3264,Z7226,Z3264,Z3264⟩⟩,⟨⟨Z722,Z5023,Z722,Z722⟩,⟨(R u29 Z1564 29),(R (R (R Z5652 u62 62) u126 126) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6512,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,(R (R Z7411 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7517,(R u65 Z130 65)⟩,⟨Z1122,Z5173,Z1122,Z1122⟩,⟨Z1927,(R (R Z5848 u62 62) u126 126),Z1927,Z1927⟩,⟨(R Z2781 u126 126),Z6813,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u72 Z391 72),Z4378,(R Z7663 u104 104),(R u72 Z391 72)⟩,⟨Z1242,(R Z5306 u127 127),Z1242,Z1242⟩,⟨Z2185,(R (R Z6175 u16 16) u80 80),Z2185,Z2185⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7009 u44 44) u104 104),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z556,Z4926,(R Z7804 u104 104),Z556⟩,⟨(R u124 Z1455 124),(R Z5542 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),Z6383,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,(R (R Z7297 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5061 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1631 u16 16),(R Z5687 u91 91),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2523 49),(R Z6574 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R (R Z7429 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z5103 u91 91),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,(R Z4075 u91 91),(R Z7571 u44 44),Z267⟩,⟨Z1154,(R Z5221 u127 127),Z1154,Z1154⟩,⟨(R Z1974 u104 104),Z5982,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2842,(R Z6848 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z471,Z4526,Z7696,Z471⟩,⟨Z1327,(R Z5443 u91 91),Z1327,Z1327⟩,⟨Z2238,(R (R Z6299 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u124 Z3086 124),Z7089,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z600,Z4973,Z600,Z600⟩,⟨(R u93 Z1491 93),(R Z5593 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6434,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,(R Z7336 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z1001 20),(R (R Z5125 u62 62) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1786 u39 39),(R Z5755 u100 100),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6771 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,(R (R Z4182 u62 62) u126 126),(R (R Z7605 u44 44) u104 104),Z292⟩,⟨Z1183,(R Z5249 u91 91),Z1183,Z1183⟩,⟨Z2047,Z6032,Z2047,Z2047⟩,⟨Z2864,Z6918,Z2864,Z2864⟩⟩,⟨⟨Z500,(R (R Z4616 u62 62) u126 126),(R Z7734 u44 44),Z500⟩,⟨Z1359,Z5477,Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3102 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5002 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5621,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6472,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3501,(R (R Z7399 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R Z7494 u44 44),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R Z5147 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z5801 u127 127),Z1837,Z1837⟩,⟨(R Z2755 u62 62),Z6793,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4317,Z7642,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1210,Z5280,Z1210,Z1210⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨(R Z2891 u104 104),Z6957,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z519,(R (R (R Z4730 u62 62) u126 126) u127 127),(R Z7775 u104 104),Z519⟩,⟨Z1414,(R Z5525 u91 91),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6351,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3284,(R Z7240 u104 104),Z3284,Z3284⟩⟩,⟨⟨(R Z748 u16 16),Z5042,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5657 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R Z6538 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3574,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3848,Z7525,(R Z163 u8 8)⟩,⟨Z1132,Z5179,Z1132,Z1132⟩,⟨Z1937,(R (R Z5855 u62 62) u126 126),Z1937,Z1937⟩,⟨(R Z2785 u126 126),Z6820,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R (R Z4414 u62 62) u126 126),(R Z7669 u44 44),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1254,Z5420,Z1254,Z1254⟩,⟨Z2189,Z6186,Z2189,Z2189⟩,⟨(R u124 Z2987 124),(R Z7017 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4933,(R Z7814 u104 104),(R Z562 u91 91)⟩,⟨(R u29 Z1469 29),Z5553,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z6400,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,(R (R Z7301 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z894 20),Z5066,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1643,(R Z5693 u91 91),Z1643,Z1643⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R (R Z7434 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,(R (R Z7459 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z988 u91 91),Z5109,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1733,(R (R Z5736 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2587 49),Z6734,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4099,Z7576,(R u72 Z276 72)⟩,⟨Z1164,Z5226,Z1164,Z1164⟩,⟨(R u103 Z2016 103),Z5990,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2846,(R (R Z6856 u44 44) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z477,(R (R Z4546 u62 62) u126 126),(R (R Z7705 u44 44) u104 104),Z477⟩,⟨Z1336,(R Z5450 u91 91),Z1336,Z1336⟩,⟨Z2269,(R (R Z6304 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u124 Z3090 124),Z7117,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z607,Z4980,Z607,Z607⟩,⟨(R u93 Z1495 93),Z5601,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3454,(R Z7346 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R (R Z7477 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),(R Z5129 u91 91),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1809 103),(R Z5770 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u20 Z2647 20),(R (R Z6780 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z314,Z4194,(R Z7612 u44 44),Z314⟩,⟨Z1195,(R (R Z5257 u91 91) u127 127),Z1195,Z1195⟩,⟨(R (R Z2055 u8 8) u39 39),Z6046,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2870,(R (R Z6936 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z504,(R (R Z4685 u62 62) u126 126),(R Z7743 u104 104),Z504⟩,⟨Z1369,(R (R Z5492 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),Z5008,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),Z5634,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),Z6480,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3528,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,Z7501,(R u65 Z116 65)⟩,⟨Z1098,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1098,Z1098⟩,⟨Z1871,(R Z5813 u127 127),Z1871,Z1871⟩,⟨(R Z2760 u62 62),Z6800,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4329 u100 100),Z7646,(R u103 Z342 103)⟩,⟨(R u20 Z1219 20),(R (R Z5296 u62 62) u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2164,Z6090,Z2164,Z2164⟩,⟨(R u49 Z2908 49),Z6973,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z536,Z4906,Z7786,Z536⟩,⟨Z1419,(R Z5532 u100 100),Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z6358,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,(R Z7257 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5049 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5662 u91 91) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7421 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,Z7533,(R u1 Z195 1)⟩,⟨Z1137,(R (R Z5185 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1946,(R (R Z5864 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2802,Z6828,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z414 1),Z4426,Z7674,(R u1 Z414 1)⟩,⟨Z1278,Z5426,Z1278,Z1278⟩,⟨(R Z2212 u44 44),(R Z6207 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z567,(R Z4954 u91 91),(R Z7823 u44 44),Z567⟩,⟨(R u29 Z1474 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),Z6408,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,(R (R Z7305 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z908,(R (R Z5071 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1653 u80 80),(R (R (R Z5700 u62 62) u91 91) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3637,(R (R Z7438 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36255 ok36255)
